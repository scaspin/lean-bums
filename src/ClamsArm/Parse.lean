import ClamsArm.Syntax

namespace ClamsArm.Parse

abbrev P := Except String

structure Reg where
  index : Nat
  width : Width
  isSp : Bool
  deriving Repr

def parseReg (text : String) : Option Reg :=
  let t := text.trimAscii.toString.toLower
  if t == "sp" then some ⟨31, .w64, true⟩
  else if t == "wsp" then some ⟨31, .w32, true⟩
  else if t == "xzr" then some ⟨31, .w64, false⟩
  else if t == "wzr" then some ⟨31, .w32, false⟩
  else if t == "lr" then some ⟨30, .w64, false⟩
  else if t == "fp" then some ⟨29, .w64, false⟩
  else match t.toList with
    | 'x' :: digits =>
      (String.ofList digits).toNat?.bind fun n => if n < 31 then some ⟨n, .w64, false⟩ else none
    | 'w' :: digits =>
      (String.ofList digits).toNat?.bind fun n => if n < 31 then some ⟨n, .w32, false⟩ else none
    | _ => none

def gpr (text : String) : P Reg :=
  match parseReg text with
  | some r => if r.isSp then throw s!"{text} is the stack pointer here" else pure r
  | none => throw s!"not a general register: {text}"

def gprOrSp (text : String) : P Reg :=
  match parseReg text with
  | some r => if r.index == 31 && !r.isSp then throw s!"{text} is the zero register here" else pure r
  | none => throw s!"not a register: {text}"

inductive Tok where
  | num (n : Int)
  | sym (c : Char)
  deriving Repr, BEq

partial def tokenize (cs : List Char) (acc : Array Tok) : P (Array Tok) :=
  match cs with
  | [] => pure acc
  | c :: rest =>
    if c == ' ' || c == '\t' then tokenize rest acc
    else if c.isDigit then
      let (digits, rest') := (c :: rest).span fun d => d.isAlphanum
      let text := String.ofList digits
      let value :=
        if text.startsWith "0x" || text.startsWith "0X" then
          (text.drop 2).toString.toList.foldl (fun (acc : Option Nat) d =>
            acc.bind fun a =>
              let v := if d.isDigit then some (d.toNat - '0'.toNat)
                else if 'a' ≤ d.toLower && d.toLower ≤ 'f' then some (d.toLower.toNat - 'a'.toNat + 10)
                else none
              v.map fun v => 16 * a + v) (some 0)
        else text.toNat?
      match value with
      | some v => tokenize rest' (acc.push (.num v))
      | none => throw s!"bad number {text}"
    else if "+-*()<>~".contains c then
      match c, rest with
      | '<', '<' :: rest' => tokenize rest' (acc.push (.sym 'L'))
      | '>', '>' :: rest' => tokenize rest' (acc.push (.sym 'R'))
      | _, _ => tokenize rest (acc.push (.sym c))
    else throw s!"unexpected {c} in an immediate"

mutual
partial def expr (ts : List Tok) : P (Int × List Tok) := do
  let (v, ts) ← term ts
  exprRest v ts
partial def exprRest (v : Int) (ts : List Tok) : P (Int × List Tok) :=
  match ts with
  | .sym '+' :: ts => do let (w, ts) ← term ts; exprRest (v + w) ts
  | .sym '-' :: ts => do let (w, ts) ← term ts; exprRest (v - w) ts
  | .sym 'L' :: ts => do let (w, ts) ← term ts; exprRest (v * 2 ^ w.toNat) ts
  | .sym 'R' :: ts => do let (w, ts) ← term ts; exprRest (v / 2 ^ w.toNat) ts
  | _ => pure (v, ts)
partial def term (ts : List Tok) : P (Int × List Tok) := do
  let (v, ts) ← atom ts
  termRest v ts
partial def termRest (v : Int) (ts : List Tok) : P (Int × List Tok) :=
  match ts with
  | .sym '*' :: ts => do let (w, ts) ← atom ts; termRest (v * w) ts
  | _ => pure (v, ts)
partial def atom (ts : List Tok) : P (Int × List Tok) :=
  match ts with
  | .num n :: ts => pure (n, ts)
  | .sym '-' :: ts => do let (v, ts) ← atom ts; pure (-v, ts)
  | .sym '~' :: ts => do let (v, ts) ← atom ts; pure (-v - 1, ts)
  | .sym '(' :: ts => do
    let (v, ts) ← expr ts
    match ts with
    | .sym ')' :: ts => pure (v, ts)
    | _ => throw "unbalanced parenthesis"
  | _ => throw "bad immediate"
end

def immediate (text : String) : P Int := do
  let t := text.trimAscii.toString
  let t := if t.startsWith "#" then (t.drop 1).toString else t
  let ts ← tokenize t.toList #[]
  let (v, rest) ← expr ts.toList
  if rest.isEmpty then pure v else throw s!"trailing input in {text}"

def isImmediate (text : String) : Bool :=
  let t := text.trimAscii.toString
  t.startsWith "#" || (t.toList.head?.map Char.isDigit |>.getD false)

def splitOperands (text : String) : List String :=
  let (parts, current, _, _) := text.toList.foldl (fun (acc : List String × List Char × Nat × Bool) c =>
    let (parts, current, depth, quoted) := acc
    if c == '\'' then (parts, current ++ [c], depth, !quoted)
    else if quoted then (parts, current ++ [c], depth, quoted)
    else if c == ',' && depth == 0 then (parts ++ [String.ofList current], [], depth, quoted)
    else if c == '[' || c == '{' then (parts, current ++ [c], depth + 1, quoted)
    else if c == ']' || c == '}' then (parts, current ++ [c], depth - 1, quoted)
    else (parts, current ++ [c], depth, quoted)) ([], [], 0, false)
  (parts ++ [String.ofList current]).map (·.trimAscii.toString) |>.filter (· ≠ "")

def charLiteral? (text : String) : Option Int :=
  match text.toList with
  | ['\'', c, '\''] => some c.toNat
  | _ => none

def parseCond (text : String) : Option Cond :=
  match text.toLower with
  | "eq" => some .eq | "ne" => some .ne
  | "cs" | "hs" => some .cs | "cc" | "lo" => some .cc
  | "mi" => some .mi | "pl" => some .pl | "vs" => some .vs | "vc" => some .vc
  | "hi" => some .hi | "ls" => some .ls | "ge" => some .ge | "lt" => some .lt
  | "gt" => some .gt | "le" => some .le | "al" => some .al | "nv" => some .nv
  | _ => none

def cond (text : String) : P Cond :=
  match parseCond text with
  | some c => pure c
  | none => throw s!"not a condition: {text}"

def parseShift (text : String) : P (ShiftType × Nat) := do
  let words := ((text.replace "#" " #").splitOn " ").filter (· ≠ "")
  match words with
  | [kind, amount] =>
    let amount ← immediate amount
    let shift ← match kind.toLower with
      | "lsl" => pure ShiftType.lsl | "lsr" => pure .lsr | "asr" => pure .asr | "ror" => pure .ror
      | other => throw s!"not a shift: {other}"
    pure (shift, amount.toNat)
  | _ => throw s!"bad shift {text}"

def natOf (v : Int) (w : Width) : Nat :=
  (v % (2 ^ w.bits : Int)).toNat

def operand (w : Width) (parts : List String) : P Operand := do
  match parts with
  | [single] =>
    if isImmediate single then pure (.imm (natOf (← immediate single) w))
    else pure (.reg (← gpr single).index .lsl 0)
  | [single, shift] =>
    if isImmediate single then
      let (kind, amount) ← parseShift shift
      if kind != .lsl then throw "an immediate shift must be lsl"
      pure (.imm (natOf ((← immediate single) * 2 ^ amount) w))
    else
      let (kind, amount) ← parseShift shift
      pure (.reg (← gpr single).index kind amount)
  | _ => throw s!"bad operand {parts}"

def address (parts : List String) : P Address := do
  match parts with
  | [inner] =>
    let inner := inner.trimAscii.toString
    let pre := inner.endsWith "!"
    let inner := if pre then (inner.dropEnd 1).trimAscii.toString else inner
    unless inner.startsWith "[" && inner.endsWith "]" do throw s!"bad address {inner}"
    let body := splitOperands ((inner.drop 1).dropEnd 1).toString
    let index := if pre then Index.pre else .offset
    match body with
    | [base] => pure ⟨(← gprOrSp base).index, .imm 0, index⟩
    | [base, off] =>
      if isImmediate off then pure ⟨(← gprOrSp base).index, .imm (← immediate off), index⟩
      else pure ⟨(← gprOrSp base).index, .reg (← gpr off).index 0, index⟩
    | [base, off, shift] =>
      let (kind, amount) ← parseShift shift
      if kind != .lsl then throw "register offsets use lsl"
      pure ⟨(← gprOrSp base).index, .reg (← gpr off).index amount, index⟩
    | _ => throw s!"bad address {inner}"
  | [inner, post] =>
    let inner := inner.trimAscii.toString
    unless inner.startsWith "[" && inner.endsWith "]" do throw s!"bad address {inner}"
    let body := splitOperands ((inner.drop 1).dropEnd 1).toString
    match body with
    | [base] =>
      if isImmediate post then pure ⟨(← gprOrSp base).index, .imm (← immediate post), .post⟩
      else pure ⟨(← gprOrSp base).index, .reg (← gpr post).index 0, .post⟩
    | _ => throw s!"bad post-indexed address {inner}"
  | _ => throw s!"bad address {parts}"

def loadShape (mnemonic : String) : Option (Nat × Bool) :=
  match mnemonic with
  | "ldr" | "ldur" => some (0, false)
  | "ldrb" | "ldurb" => some (1, false)
  | "ldrh" | "ldurh" => some (2, false)
  | "ldrsb" | "ldursb" => some (1, true)
  | "ldrsh" | "ldursh" => some (2, true)
  | "ldrsw" | "ldursw" => some (4, true)
  | _ => none

def storeShape (mnemonic : String) : Option Nat :=
  match mnemonic with
  | "str" | "stur" => some 0
  | "strb" | "sturb" => some 1
  | "strh" | "sturh" => some 2
  | _ => none

def vecScalarReg (text : String) : Option (Nat × Nat) :=
  let t := text.trimAscii.toString.toLower
  match t.toList with
  | c :: digits =>
    let bytes := match c with
      | 'q' => some 16 | 'd' => some 8 | 's' => some 4 | 'h' => some 2 | 'b' => some 1
      | _ => none
    bytes.bind fun b => (String.ofList digits).toNat?.bind fun n =>
      if n < 32 then some (n, b) else none
  | [] => none

def arrangedReg (text : String) : Option (Nat × Nat) :=
  let t := text.trimAscii.toString.toLower
  match t.splitOn "." with
  | [name, arrangement] =>
    match name.toList with
    | 'v' :: digits =>
      let bytes := match arrangement with
        | "16b" | "8h" | "4s" | "2d" | "1q" => some 16
        | "8b" | "4h" | "2s" | "1d" => some 8
        | _ => none
      bytes.bind fun b => (String.ofList digits).toNat?.bind fun n =>
        if n < 32 then some (n, b) else none
    | _ => none
  | _ => none

def vecList (text : String) : P (List Nat × Nat) := do
  let t := text.trimAscii.toString
  unless t.startsWith "{" && t.endsWith "}" do throw s!"bad register list {t}"
  let body := ((t.drop 1).dropEnd 1).toString
  let regs ← match body.splitOn "-" with
    | [first, last] =>
      match arrangedReg first, arrangedReg last with
      | some (a, b), some (c, b') =>
        if b != b' then throw s!"mixed arrangement {t}"
        let count := (c + 32 - a) % 32 + 1
        if count > 4 then throw s!"long list {t}"
        pure ((List.range count).map (fun k => ((a + k) % 32, b)))
      | _, _ => throw s!"bad register list {t}"
    | _ =>
      (body.splitOn ",").mapM fun part =>
        match arrangedReg part with
        | some r => pure r
        | none => throw s!"bad register {part}"
  match regs with
  | [] => throw "empty register list"
  | (_, bytes) :: _ =>
    unless regs.all (·.2 == bytes) do throw s!"mixed arrangement {t}"
    unless (regs.map (·.1)).zip ((regs.map (·.1)).drop 1) |>.all (fun (a, b) => b == (a + 1) % 32) do
      throw s!"registers not consecutive {t}"
    pure (regs.map (·.1), bytes)

def isVecOperand (text : String) : Bool :=
  let t := text.trimAscii.toString.toLower
  t.startsWith "{" || (vecScalarReg t).isSome ||
    (match t.toList with
      | 'v' :: rest => (rest.head?.map Char.isDigit).getD false
      | _ => false)

def vecComputeMnemonics : List String :=
  ["aese", "aesmc", "aesd", "aesimc", "eor", "eor3", "bcax", "rax1", "xar", "add", "addp", "addv",
   "sub", "ext", "mov", "movi", "mvni", "ins", "dup", "pmull", "pmull2", "mul", "mla", "mls",
   "sqrdmulh", "sqdmulh", "smull", "smull2", "umull", "umull2", "smlal", "smlal2", "smlsl",
   "smlsl2", "umlal", "umlal2", "rev16", "rev32", "rev64", "ushr", "sshr", "srshr", "urshr",
   "ushl", "sshl", "shl", "sli", "sri", "usra", "ssra", "shrn", "shrn2", "rshrn", "rshrn2",
   "xtn", "xtn2", "ushll", "ushll2", "sshll", "sshll2", "uxtl", "uxtl2", "sxtl", "sxtl2",
   "tbl", "tbx", "trn1", "trn2", "uzp1", "uzp2", "zip1", "zip2", "and", "orr", "orn", "bic",
   "not", "mvn", "bit", "bif", "bsl", "abs", "neg", "cnt", "uaddlv", "umaxv", "uminv", "umin",
   "umax", "smin", "smax", "cmeq", "cmge", "cmgt", "cmhi", "cmhs", "cmle", "cmlt", "cmtst",
   "fmov", "sha1c", "sha1h", "sha1m", "sha1p", "sha1su0", "sha1su1", "sha256h", "sha256h2",
   "sha256su0", "sha256su1", "sha512h", "sha512h2", "sha512su0", "sha512su1"]

def vecToGprMnemonics : List String := ["umov", "smov", "mov", "fmov"]

def vecMemory (mnemonic : String) : Option Bool :=
  match mnemonic with
  | "ldr" | "ldur" | "ldp" | "ld1" | "ld2" | "ld3" | "ld4" => some false
  | "str" | "stur" | "stp" | "st1" | "st2" | "st3" | "st4" => some true
  | _ => none

def elemBytes (arrangement : String) : Option Nat :=
  match arrangement.trimAscii.toString.toLower with
  | "b" | "16b" | "8b" => some 1
  | "h" | "8h" | "4h" => some 2
  | "s" | "4s" | "2s" => some 4
  | "d" | "2d" | "1d" => some 8
  | _ => none

def listElemBytes (text : String) : Option Nat :=
  let body := text.trimAscii.toString.replace "{" "" |>.replace "}" ""
  match ((body.splitOn ",").head!.splitOn "-").head!.splitOn "." with
  | [_, arrangement] => elemBytes arrangement
  | _ => none

def structChunks (regs : List Nat) (regBytes e : Nat) : List Chunk :=
  (List.range (regBytes / e)).flatMap fun i =>
    regs.zipIdx.map fun (r, k) => ⟨r, (i * regs.length + k) * e, 8 * e * i, e⟩

def laneChunk (text : String) : Option Chunk :=
  match text.trimAscii.toString.splitOn "}" with
  | [reg, lane] =>
    let reg := reg.replace "{" ""
    let lane := lane.trimAscii.toString
    if lane.startsWith "[" && lane.endsWith "]" then
      (((lane.drop 1).dropEnd 1).toString.toNat?).bind fun index =>
        match reg.trimAscii.toString.toLower.splitOn "." with
        | [name, arrangement] =>
          match name.toList with
          | 'v' :: digits =>
            (String.ofList digits).toNat?.bind fun n =>
              (elemBytes arrangement).bind fun e =>
                if n < 32 && 8 * e * (index + 1) ≤ 128 then some ⟨n, 0, 8 * e * index, e⟩ else none
          | _ => none
        | _ => none
    else none
  | _ => none

def elemInstruction (mnemonic : String) (ops : List String) : P (Option Instr) := do
  match mnemonic, ops with
  | "ld1", first :: rest | "st1", first :: rest =>
    match laneChunk first with
    | some c =>
      let a ← address rest
      pure (some (if mnemonic == "st1" then .vecStoreElems [c] a else .vecLoadElems [] [c] a))
    | none => pure none
  | "ld2", first :: rest | "ld3", first :: rest | "ld4", first :: rest
  | "st2", first :: rest | "st3", first :: rest | "st4", first :: rest =>
    let (regs, regBytes) ← vecList first
    let some e := listElemBytes first | throw s!"bad arrangement {first}"
    let count := (mnemonic.drop 2).toString.toNat!
    unless regs.length == count do throw s!"wrong register count {first}"
    let cs := structChunks regs regBytes e
    let a ← address rest
    pure (some (if mnemonic.startsWith "st" then .vecStoreElems cs a else .vecLoadElems regs cs a))
  | "ld1r", first :: rest | "ld2r", first :: rest | "ld3r", first :: rest | "ld4r", first :: rest =>
    let (regs, regBytes) ← vecList first
    let some e := listElemBytes first | throw s!"bad arrangement {first}"
    let count := ((mnemonic.drop 2).take 1).toString.toNat!
    unless regs.length == count do throw s!"wrong register count {first}"
    let cs := regs.zipIdx.flatMap fun (r, k) =>
      (List.range (regBytes / e)).map fun i => (⟨r, k * e, 8 * e * i, e⟩ : Chunk)
    let a ← address rest
    pure (some (.vecLoadElems regs cs a))
  | _, _ => pure none

def vectorInstruction (mnemonic : String) (ops : List String) : P Instr := do
  if let some i ← elemInstruction mnemonic ops then return i
  match vecMemory mnemonic, ops with
  | some store, first :: rest =>
    let (regs, bytes, rest) ← match mnemonic with
      | "ld1" | "st1" =>
        let (regs, bytes) ← vecList first
        pure (regs, bytes, rest)
      | "ldp" | "stp" =>
        match vecScalarReg first, rest with
        | some (a, b), second :: rest' =>
          match vecScalarReg second with
          | some (c, b') => if b == b' then pure ([a, c], b, rest') else throw "mixed pair"
          | none => throw s!"bad pair {ops}"
        | _, _ => throw s!"bad pair {ops}"
      | _ =>
        match vecScalarReg first with
        | some (a, b) => pure ([a], b, rest)
        | none => throw s!"bad vector register {first}"
    let a ← address rest
    pure (if store then .vecStore regs bytes a else .vecLoad regs bytes a)
  | _, first :: _ =>
    match parseReg first with
    | some rd =>
      if vecToGprMnemonics.contains mnemonic then pure (.vecToGpr rd.index s!"{mnemonic} {ops}")
      else throw s!"unsupported vector-to-register {mnemonic}"
    | none =>
      if vecComputeMnemonics.contains mnemonic then pure (.vecCompute s!"{mnemonic} {ops}")
      else throw s!"unsupported vector instruction {mnemonic}"
  | _, [] => throw s!"bad vector instruction {mnemonic}"

def branchCondition (mnemonic : String) : Option Cond :=
  if mnemonic.startsWith "b." then parseCond (mnemonic.drop 2).toString
  else if mnemonic.length == 3 && mnemonic.startsWith "b" && mnemonic != "bic" then
    parseCond (mnemonic.drop 1).toString
  else none

def instruction (labels : String → Option Nat) (mnemonic : String) (ops : List String) :
    P Instr := do
  let target (name : String) : P Nat :=
    match labels name.trimAscii.toString with
    | some t => pure t
    | none => throw s!"unknown label {name}"
  if ops.any isVecOperand then return ← vectorInstruction mnemonic ops
  match mnemonic, ops with
  | "nop", [] => pure .nop
  | "ret", [] => pure .ret
  | "ret", ["x30"] => pure .ret
  | "b", [l] => pure (.branch (← target l))
  | "cbz", [r, l] => let r ← gpr r; pure (.compareBranch false r.width r.index (← target l))
  | "cbnz", [r, l] => let r ← gpr r; pure (.compareBranch true r.width r.index (← target l))
  | "tbz", [r, b, l] => pure (.testBranch false (← gpr r).index (← immediate b).toNat (← target l))
  | "tbnz", [r, b, l] => pure (.testBranch true (← gpr r).index (← immediate b).toNat (← target l))
  | m@"add", rd :: rn :: rest | m@"adds", rd :: rn :: rest
  | m@"sub", rd :: rn :: rest | m@"subs", rd :: rn :: rest =>
    let op := if m.startsWith "add" then AddSubOp.add else .sub
    let setFlags := m.endsWith "s"
    let isImm := match rest with
      | first :: _ => isImmediate first
      | [] => false
    if isImm then
      let rd ← if setFlags then gpr rd else gprOrSp rd
      let rn ← gprOrSp rn
      pure (.addSub op setFlags rd.width rd.index rn.index (← operand rd.width rest))
    else if (parseReg rn).any (·.isSp) then
      let rd ← gprOrSp rd
      if setFlags then throw s!"unsupported {m} from sp"
      match ← operand .w64 rest with
      | .reg index .lsl amount =>
        pure (if op == .add then .addSpReg rd.index index amount else .subSpReg rd.index index amount)
      | _ => throw s!"unsupported operand for {m} from sp"
    else
      let rd ← gpr rd
      pure (.addSub op setFlags rd.width rd.index (← gpr rn).index (← operand rd.width rest))
  | m@"cmp", rn :: rest | m@"cmn", rn :: rest =>
    let op := if m == "cmn" then AddSubOp.add else .sub
    let isImm := rest.head?.map isImmediate |>.getD false
    let rn ← if isImm then gprOrSp rn else gpr rn
    pure (.addSub op true rn.width 31 rn.index (← operand rn.width rest))
  | m@"neg", rd :: rest | m@"negs", rd :: rest =>
    let rd ← gpr rd
    pure (.addSub .sub (m == "negs") rd.width rd.index 31 (← operand rd.width rest))
  | m@"adc", [rd, rn, rm] | m@"adcs", [rd, rn, rm] | m@"sbc", [rd, rn, rm] | m@"sbcs", [rd, rn, rm] =>
    let rd ← gpr rd
    let op := if m.startsWith "adc" then AddSubOp.add else .sub
    pure (.addSubCarry op (m.endsWith "s") rd.width rd.index (← gpr rn).index (← gpr rm).index)
  | m@"ngc", [rd, rm] | m@"ngcs", [rd, rm] =>
    let rd ← gpr rd
    pure (.addSubCarry .sub (m == "ngcs") rd.width rd.index 31 (← gpr rm).index)
  | m, rd :: rn :: rest =>
    match m with
    | "and" | "ands" | "orr" | "eor" | "bic" | "bics" | "orn" | "eon" =>
      let op := match m with
        | "and" | "ands" => LogicalOp.and | "orr" => .orr | "eor" => .eor
        | "bic" | "bics" => .bic | "orn" => .orn | _ => .eon
      let setFlags := m == "ands" || m == "bics"
      let isImm := rest.head?.map isImmediate |>.getD false
      let rd ← if isImm && !setFlags then gprOrSp rd else gpr rd
      pure (.logical op setFlags rd.width rd.index (← gpr rn).index (← operand rd.width rest))
    | _ => other m (rd :: rn :: rest)
  | m, ops => other m ops
where
  other (m : String) (ops : List String) : P Instr := do
    let target (name : String) : P Nat :=
      match labels name.trimAscii.toString with
      | some t => pure t
      | none => throw s!"unknown label {name}"
    match m, ops with
    | "tst", rn :: rest =>
      let rn ← gpr rn
      pure (.logical .and true rn.width 31 rn.index (← operand rn.width rest))
    | "mvn", rd :: rest =>
      let rd ← gpr rd
      pure (.logical .orn false rd.width rd.index 31 (← operand rd.width rest))
    | "mov", [rd, src] =>
      if isImmediate src then
        let rd ← gpr rd
        pure (.movz rd.width rd.index (natOf (← immediate src) rd.width))
      else
        let d := parseReg rd
        let s := parseReg src
        match d, s with
        | some d, some s =>
          if d.isSp || s.isSp then pure (.addSub .add false d.width d.index s.index (.imm 0))
          else pure (.logical .orr false d.width d.index 31 (.reg s.index .lsl 0))
        | _, _ => throw s!"bad mov {ops}"
    | "movz", rd :: rest =>
      let rd ← gpr rd
      match ← operand rd.width rest with
      | .imm v => pure (.movz rd.width rd.index v)
      | _ => throw "movz needs an immediate"
    | "movn", rd :: rest =>
      let rd ← gpr rd
      match ← operand rd.width rest with
      | .imm v => pure (.movz rd.width rd.index (natOf (-(v : Int) - 1) rd.width))
      | _ => throw "movn needs an immediate"
    | "movk", [rd, v] =>
      let rd ← gpr rd
      pure (.movk rd.width rd.index (← immediate v).toNat 0)
    | "movk", [rd, v, shift] =>
      let rd ← gpr rd
      let (_, amount) ← parseShift shift
      pure (.movk rd.width rd.index (← immediate v).toNat amount)
    | "csel", [rd, rn, rm, c] | "csinc", [rd, rn, rm, c]
    | "csinv", [rd, rn, rm, c] | "csneg", [rd, rn, rm, c] =>
      let op := match m with
        | "csel" => CondSelOp.csel | "csinc" => .csinc | "csinv" => .csinv | _ => .csneg
      let rd ← gpr rd
      pure (.condSel op rd.width rd.index (← gpr rn).index (← gpr rm).index (← cond c))
    | "cset", [rd, c] =>
      let rd ← gpr rd
      pure (.condSel .csinc rd.width rd.index 31 31 (← cond c).invert)
    | "csetm", [rd, c] =>
      let rd ← gpr rd
      pure (.condSel .csinv rd.width rd.index 31 31 (← cond c).invert)
    | "cinc", [rd, rn, c] | "cinv", [rd, rn, c] | "cneg", [rd, rn, c] =>
      let op := match m with | "cinc" => CondSelOp.csinc | "cinv" => .csinv | _ => .csneg
      let rd ← gpr rd
      let rn ← gpr rn
      pure (.condSel op rd.width rd.index rn.index rn.index (← cond c).invert)
    | "ccmp", [rn, op, nzcv, c] | "ccmn", [rn, op, nzcv, c] =>
      let rn ← gpr rn
      pure (.condCmp (m == "ccmn") rn.width rn.index (← operand rn.width [op])
        (← immediate nzcv).toNat (← cond c))
    | "mul", [rd, rn, rm] | "mneg", [rd, rn, rm] =>
      let rd ← gpr rd
      pure (.mulAdd (m == "mneg") rd.width rd.index (← gpr rn).index (← gpr rm).index 31)
    | "madd", [rd, rn, rm, ra] | "msub", [rd, rn, rm, ra] =>
      let rd ← gpr rd
      pure (.mulAdd (m == "msub") rd.width rd.index (← gpr rn).index (← gpr rm).index
        (← gpr ra).index)
    | "rev", [rd, rn] =>
      let rd ← gpr rd
      pure (.reverseBytes (rd.width.bits / 8) rd.width rd.index (← gpr rn).index)
    | "rev16", [rd, rn] =>
      let rd ← gpr rd
      pure (.reverseBytes 2 rd.width rd.index (← gpr rn).index)
    | "rev32", [rd, rn] =>
      let rd ← gpr rd
      if rd.width = .w32 then throw "rev32 needs an x register"
      pure (.reverseBytes 4 rd.width rd.index (← gpr rn).index)
    | "rbit", [rd, rn] =>
      let rd ← gpr rd
      pure (.reverseBits rd.width rd.index (← gpr rn).index)
    | "clz", [rd, rn] =>
      let rd ← gpr rd
      pure (.countLeadingZeros rd.width rd.index (← gpr rn).index)
    | "umulh", [rd, rn, rm] => pure (.mulHigh false (← gpr rd).index (← gpr rn).index (← gpr rm).index)
    | "smulh", [rd, rn, rm] => pure (.mulHigh true (← gpr rd).index (← gpr rn).index (← gpr rm).index)
    | "lsl", [rd, rn, amount] | "lsr", [rd, rn, amount] | "asr", [rd, rn, amount]
    | "ror", [rd, rn, amount] =>
      let shift := match m with
        | "lsl" => ShiftType.lsl | "lsr" => .lsr | "asr" => .asr | _ => .ror
      let rd ← gpr rd
      let rn ← gpr rn
      if isImmediate amount then
        let k := (← immediate amount).toNat
        if k ≥ rd.width.bits then throw s!"shift {k} out of range"
        pure (.logical .orr false rd.width rd.index 31 (.reg rn.index shift k))
      else pure (.shiftVar shift rd.width rd.index rn.index (← gpr amount).index)
    | "lslv", [rd, rn, rm] | "lsrv", [rd, rn, rm] | "asrv", [rd, rn, rm] | "rorv", [rd, rn, rm] =>
      let shift := match m with
        | "lslv" => ShiftType.lsl | "lsrv" => .lsr | "asrv" => .asr | _ => .ror
      let rd ← gpr rd
      pure (.shiftVar shift rd.width rd.index (← gpr rn).index (← gpr rm).index)
    | "sbfx", [rd, rn, lsb, width] | "ubfx", [rd, rn, lsb, width] =>
      let rd ← gpr rd
      let lsb := (← immediate lsb).toNat
      let width := (← immediate width).toNat
      if width == 0 || lsb + width > rd.width.bits then throw s!"bad bitfield {lsb} {width}"
      pure (.bitfield (m == "sbfx") rd.width rd.index (← gpr rn).index lsb width)
    | "extr", [rd, rn, rm, lsb] =>
      let rd ← gpr rd
      pure (.extr rd.width rd.index (← gpr rn).index (← gpr rm).index (← immediate lsb).toNat)
    | "ldp", rt :: rt2 :: rest =>
      let rt ← gpr rt
      pure (.loadPair rt.width rt.index (← gpr rt2).index (← address rest))
    | "stp", rt :: rt2 :: rest =>
      let rt ← gpr rt
      pure (.storePair rt.width rt.index (← gpr rt2).index (← address rest))
    | m, rt :: rest =>
      match loadShape m, storeShape m, branchCondition m with
      | some (bytes, signed), _, _ =>
        let rt ← gpr rt
        let bytes := if bytes == 0 then rt.width.bytes else bytes
        pure (.load bytes signed rt.width rt.index (← address rest))
      | _, some bytes, _ =>
        let rt ← gpr rt
        let bytes := if bytes == 0 then rt.width.bytes else bytes
        pure (.store bytes rt.index (← address rest))
      | _, _, some c =>
        match rest with
        | [] => pure (.branchCond c (← target rt))
        | _ => throw s!"bad branch {m} {ops}"
      | _, _, _ => throw s!"unsupported instruction {m} {ops}"
    | m, ops => throw s!"unsupported instruction {m} {ops}"

structure Line where
  number : Nat
  text : String

def statements (source : String) : Array Line := Id.run do
  let mut out := #[]
  let mut number := 0
  for raw in source.splitOn "\n" do
    number := number + 1
    for piece in raw.splitOn "%%" do
      let piece := (piece.splitOn "//").head!.trimAscii.toString
      if piece.isEmpty || piece.startsWith "#" then continue
      out := out.push ⟨number, piece⟩
  return out

def labelOf (text : String) : Option (String × String) :=
  match text.splitOn ":" with
  | [name, rest] =>
    let name := name.trimAscii.toString
    if !name.isEmpty && name.all (fun c => c.isAlphanum || c == '_' || c == '.' || c == '$')
      then some (name, rest.trimAscii.toString) else none
  | _ => none

structure Parsed where
  program : Program
  lines : Array Nat
  labels : List (String × Nat)
  dataLabels : List (String × Nat)
  data : Array UInt8
  unsupported : List (Nat × String)
  dataAlign : Nat

def mnemonicAndOperands (text : String) : String × List String :=
  match text.splitOn " " |>.filter (· ≠ "") with
  | [] => ("", [])
  | m :: rest =>
    let m := m.trimAscii.toString
    let (m, rest) := match m.splitOn "\t" with
      | [single] => (single, String.intercalate " " rest)
      | first :: more => (first, String.intercalate " " (more ++ rest))
      | [] => (m, String.intercalate " " rest)
    (m.toLower, splitOperands rest)

def mentions (text part : String) : Bool := (text.splitOn part).length > 1

def isDataSection (directive : String) : Option Bool :=
  let d := directive.trimAscii.toString
  if d == ".text" then some false
  else if d.startsWith ".section" then some (!(mentions d "__text" || mentions d ".text"))
  else if d == ".const" || d == ".rodata" || d == ".data" then some true
  else none

def littleEndian (value : Int) (bytes : Nat) : List UInt8 :=
  let v := (value % (2 ^ (8 * bytes) : Int)).toNat
  (List.range bytes).map fun k => (v / 2 ^ (8 * k) % 256).toUInt8

def dataBytes (directive : String) (offset : Nat) : P (Option (List UInt8)) := do
  let words := directive.trimAscii.toString
  let (name, rest) := match words.splitOn " " with
    | first :: more => (first, String.intercalate " " more)
    | [] => ("", "")
  let width := match name with
    | ".quad" | ".xword" | ".dword" => some 8
    | ".long" | ".word" | ".int" => some 4
    | ".short" | ".hword" => some 2
    | ".byte" => some 1
    | _ => none
  match width with
  | some w =>
    let values ← (splitOperands rest).mapM fun v => match charLiteral? v with
      | some c => pure c
      | none => immediate v
    pure (some (values.flatMap (littleEndian · w)))
  | none =>
    if name == ".align" || name == ".p2align" then
      let k := (← immediate rest).toNat
      let step := 2 ^ k
      pure (some (List.replicate ((step - offset % step) % step) 0))
    else if name == ".balign" then
      let step := (← immediate rest).toNat
      pure (some (List.replicate ((step - offset % step) % step) 0))
    else pure none

def alignExponent (directive : String) : P Nat := do
  let words := directive.trimAscii.toString
  let (name, rest) := match words.splitOn " " with
    | first :: more => (first, String.intercalate " " more)
    | [] => ("", "")
  if name == ".align" || name == ".p2align" then
    pure (← immediate rest).toNat
  else if name == ".balign" then
    let step := (← immediate rest).toNat
    pure (if 2 ^ step.log2 = step then step.log2 else 0)
  else pure 0

def splitReference (text : String) (marker : String) : Option (String × String) :=
  match text.trimAscii.toString.splitOn marker with
  | [label, addend] => some (label.trimAscii.toString, addend.trimAscii.toString)
  | _ => none

def dataReference (dataLabels : String → Option Nat) (text : String) (page : Bool) :
    Option (P Int) :=
  let t := text.trimAscii.toString
  let parts :=
    if page then splitReference t "@PAGE" |>.filter (fun p => !p.2.startsWith "OFF")
    else (splitReference t "@PAGEOFF").orElse fun _ =>
      if t.startsWith ":lo12:" then some ((t.drop 6).toString, "") else none
  let parts := parts.orElse fun _ =>
    if page && !t.startsWith "#" && !(t.toList.head?.map Char.isDigit |>.getD false)
    then some (t, "") else none
  parts.bind fun (label, addend) =>
    (dataLabels label).map fun base => do
      let extra ← if addend.isEmpty then pure 0 else immediate ("0" ++ addend)
      pure (base + extra)

def isTableDirective (text : String) : Bool :=
  [".quad", ".xword", ".dword", ".long", ".word", ".int", ".short", ".hword", ".byte"].any fun d =>
    text == d || text.startsWith (d ++ " ")

def parse (source : String) : P Parsed := do
  let stmts := statements source
  let mut labels : List (String × Nat) := []
  let mut dataLabels : List (String × Nat) := []
  let mut data : Array UInt8 := #[]
  let mut bodies : Array Line := #[]
  let mut inData := false
  let mut dataAlign := 0
  let mut textLabelsSinceBody : List String := []
  let mut textAlignSinceBody : Option Nat := none
  for s in stmts do
    let mut text := s.text
    repeat
      match labelOf text with
      | some (name, rest) =>
        if inData then dataLabels := dataLabels ++ [(name, data.size)]
        else
          labels := labels ++ [(name, bodies.size)]
          textLabelsSinceBody := textLabelsSinceBody ++ [name]
        text := rest
      | none => break
    if text.isEmpty then continue
    if text.startsWith "." then
      match isDataSection text with
      | some flag => inData := flag
      | none =>
        if inData then
          match ← dataBytes text data.size with
          | some bytes => data := data ++ bytes.toArray
          | none => pure ()
          dataAlign := max dataAlign (← alignExponent text)
        else if isTableDirective text then
          if let some k := textAlignSinceBody then
            match ← dataBytes s!".p2align {k}" data.size with
            | some pad => data := data ++ pad.toArray
            | none => pure ()
            dataAlign := max dataAlign k
            textAlignSinceBody := none
          dataLabels := dataLabels ++ textLabelsSinceBody.map (·, data.size)
          textLabelsSinceBody := []
          match ← dataBytes text data.size with
          | some bytes => data := data ++ bytes.toArray
          | none => pure ()
        else
          let k ← alignExponent text
          if k > 0 then textAlignSinceBody := some (max k (textAlignSinceBody.getD 0))
      continue
    if inData then continue
    textLabelsSinceBody := []
    textAlignSinceBody := none
    bodies := bodies.push ⟨s.number, text⟩
  let lookup := fun (name : String) => (labels.find? (·.1 == name)).map (·.2)
  let dataLookup := fun (name : String) => (dataLabels.find? (·.1 == name)).map (·.2)
  let mut program := #[]
  let mut unsupported := []
  for b in bodies do
    let (m, ops) := mnemonicAndOperands b.text
    let special : Option (P Instr) := match m, ops with
      | "bl", [l] => some (match lookup l with
        | some t => pure (.call t)
        | none => throw s!"unknown call target {l}")
      | "adrp", [rd, ref] => (dataReference dataLookup ref true).map fun off => do
        pure (.adrp (← gpr rd).index (← off))
      | "mrs", [rd, reg] => some (do pure (.sysRead (← gpr rd).index s!"mrs {reg}"))
      | "adr", [rd, ref] => (dataLookup ref.trimAscii.toString).map fun off => do
        pure (.adr (← gpr rd).index off)
      | "add", [rd, rn, ref] => (dataReference dataLookup ref false).map fun off => do
        pure (.addPageOffset (← gprOrSp rd).index (← gprOrSp rn).index (← off))
      | _, _ => none
    let result := match special with
      | some r => r
      | none => instruction lookup m ops
    match result with
    | .ok i => program := program.push i
    | .error e =>
      program := program.push (.unknown b.text)
      unsupported := unsupported ++ [(b.number, s!"{e}: {b.text}")]
  return ⟨program, bodies.map (·.number), labels, dataLabels, data, unsupported, dataAlign⟩

def Parsed.entry (p : Parsed) (symbol : String) : Option Nat :=
  ((p.labels.find? (·.1 == symbol)).orElse fun _ => p.labels.find? (·.1 == "_" ++ symbol)).map (·.2)

end ClamsArm.Parse
