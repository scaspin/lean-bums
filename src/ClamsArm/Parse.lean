import ClamsArm.Syntax

namespace ClamsArm.Parse

abbrev P := Except String

structure Reg where
  index : Nat
  width : Width
  isSp : Bool
  deriving Repr

def registerNumber? (digits : List Char) (count : Nat) : Option Nat :=
  (String.ofList digits).toNat?.filter (· < count)

def namedRegisters : List (String × Reg) :=
  [("sp", ⟨31, .w64, true⟩), ("wsp", ⟨31, .w32, true⟩), ("xzr", ⟨31, .w64, false⟩),
   ("wzr", ⟨31, .w32, false⟩), ("lr", ⟨30, .w64, false⟩), ("fp", ⟨29, .w64, false⟩)]

def parseReg (text : String) : Option Reg :=
  let t := text.trimAscii.toString.toLower
  (namedRegisters.lookup t).orElse fun _ =>
    match t.toList with
    | 'x' :: digits => (registerNumber? digits 31).map (⟨·, .w64, false⟩)
    | 'w' :: digits => (registerNumber? digits 31).map (⟨·, .w32, false⟩)
    | _ => none

def gpr (text : String) : P Reg :=
  match parseReg text with
  | some r => if r.isSp then throw s!"{text} is the stack pointer here" else pure r
  | none => throw s!"not a general register: {text}"

def gprOrSp (text : String) : P Reg :=
  match parseReg text with
  | some r => if r.index == 31 && !r.isSp then throw s!"{text} is the zero register here" else pure r
  | none => throw s!"not a register: {text}"

def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

def startsWithDigit (text : String) : Bool := text.toList.head?.any Char.isDigit

inductive Tok where
  | num (n : Int)
  | sym (c : Char)
  deriving Repr, BEq

def numberValue? (text : String) : Option Nat :=
  if text.startsWith "0x" || text.startsWith "0X" then
    (text.drop 2).toString.toList.foldl
      (fun acc d => do pure (16 * (← acc) + (← hexDigit? d.toLower))) (some 0)
  else text.toNat?

partial def tokenize (cs : List Char) (acc : Array Tok) : P (Array Tok) :=
  match cs with
  | [] => pure acc
  | c :: rest =>
    if c == ' ' || c == '\t' then tokenize rest acc
    else if c.isDigit then
      let (digits, rest') := (c :: rest).span Char.isAlphanum
      let text := String.ofList digits
      match numberValue? text with
      | some v => tokenize rest' (acc.push (.num v))
      | none => throw s!"bad number {text}"
    else if "+-*()<>~".contains c then
      match c, rest with
      | '<', '<' :: rest' => tokenize rest' (acc.push (.sym 'L'))
      | '>', '>' :: rest' => tokenize rest' (acc.push (.sym 'R'))
      | _, _ => tokenize rest (acc.push (.sym c))
    else throw s!"unexpected {c} in an immediate"

abbrev Parser := List Tok → P (Int × List Tok)

def sumAndShiftOps : List (Char × (Int → Int → Int)) :=
  [('+', (· + ·)), ('-', (· - ·)), ('L', fun v w => v * 2 ^ w.toNat), ('R', fun v w => v / 2 ^ w.toNat)]

def productOps : List (Char × (Int → Int → Int)) := [('*', (· * ·))]

partial def leftAssociative (ops : List (Char × (Int → Int → Int))) (operand : Parser) (v : Int) :
    Parser
  | .sym c :: ts =>
    match ops.lookup c with
    | some f => do
      let (w, ts) ← operand ts
      leftAssociative ops operand (f v w) ts
    | none => pure (v, .sym c :: ts)
  | ts => pure (v, ts)

mutual
partial def expr (ts : List Tok) : P (Int × List Tok) := do
  let (v, ts) ← term ts
  leftAssociative sumAndShiftOps term v ts
partial def term (ts : List Tok) : P (Int × List Tok) := do
  let (v, ts) ← atom ts
  leftAssociative productOps atom v ts
partial def atom : Parser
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
  t.startsWith "#" || startsWithDigit t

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

def conditionNames : List (String × Cond) :=
  [("eq", .eq), ("ne", .ne), ("cs", .cs), ("hs", .cs), ("cc", .cc), ("lo", .cc), ("mi", .mi),
   ("pl", .pl), ("vs", .vs), ("vc", .vc), ("hi", .hi), ("ls", .ls), ("ge", .ge), ("lt", .lt),
   ("gt", .gt), ("le", .le), ("al", .al), ("nv", .nv)]

def parseCond (text : String) : Option Cond := conditionNames.lookup text.toLower

def cond (text : String) : P Cond :=
  match parseCond text with
  | some c => pure c
  | none => throw s!"not a condition: {text}"

def shiftNames : List (String × ShiftType) :=
  [("lsl", .lsl), ("lsr", .lsr), ("asr", .asr), ("ror", .ror)]

def parseShift (text : String) : P (ShiftType × Nat) := do
  match ((text.replace "#" " #").splitOn " ").filter (· ≠ "") with
  | [kind, amount] =>
    let amount ← immediate amount
    let some shift := shiftNames.lookup kind.toLower | throw s!"not a shift: {kind.toLower}"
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
    let (kind, amount) ← parseShift shift
    if isImmediate single then
      if kind != .lsl then throw "an immediate shift must be lsl"
      pure (.imm (natOf ((← immediate single) * 2 ^ amount) w))
    else pure (.reg (← gpr single).index kind amount)
  | _ => throw s!"bad operand {parts}"

def bracketed (inner : String) : P (List String) := do
  unless inner.startsWith "[" && inner.endsWith "]" do throw s!"bad address {inner}"
  pure (splitOperands ((inner.drop 1).dropEnd 1).toString)

def offsetOf (text : String) : P Offset := do
  if isImmediate text then pure (.imm (← immediate text)) else pure (.reg (← gpr text).index 0)

def address : List String → P Address
  | [inner] => do
    let inner := inner.trimAscii.toString
    let pre := inner.endsWith "!"
    let inner := if pre then (inner.dropEnd 1).trimAscii.toString else inner
    let index := if pre then Index.pre else .offset
    match ← bracketed inner with
    | [base] => pure ⟨(← gprOrSp base).index, .imm 0, index⟩
    | [base, off] => pure ⟨(← gprOrSp base).index, ← offsetOf off, index⟩
    | [base, off, shift] =>
      let (kind, amount) ← parseShift shift
      if kind != .lsl then throw "register offsets use lsl"
      pure ⟨(← gprOrSp base).index, .reg (← gpr off).index amount, index⟩
    | _ => throw s!"bad address {inner}"
  | [inner, post] => do
    let inner := inner.trimAscii.toString
    match ← bracketed inner with
    | [base] => pure ⟨(← gprOrSp base).index, ← offsetOf post, .post⟩
    | _ => throw s!"bad post-indexed address {inner}"
  | parts => throw s!"bad address {parts}"

def scalarVectorBytes : List (Char × Nat) := [('q', 16), ('d', 8), ('s', 4), ('h', 2), ('b', 1)]

def laneBytes : List (String × Nat) := [("b", 1), ("h", 2), ("s", 4), ("d", 8)]

def arrangements : List (String × Nat × Option Nat) :=
  [("16b", 16, some 1), ("8b", 8, some 1), ("8h", 16, some 2), ("4h", 8, some 2),
   ("4s", 16, some 4), ("2s", 8, some 4), ("2d", 16, some 8), ("1d", 8, some 8), ("1q", 16, none)]

def elemBytes (arrangement : String) : Option Nat :=
  let a := arrangement.trimAscii.toString.toLower
  (laneBytes.lookup a).orElse fun _ => (arrangements.lookup a).bind (·.2)

def vectorNumber? (name : String) : Option Nat :=
  match name.toList with
  | 'v' :: digits => registerNumber? digits 32
  | _ => none

def vecScalarReg (text : String) : Option (Nat × Nat) :=
  match text.trimAscii.toString.toLower.toList with
  | c :: digits => do pure (← registerNumber? digits 32, ← scalarVectorBytes.lookup c)
  | [] => none

def arrangedReg (text : String) : Option (Nat × Nat) :=
  match text.trimAscii.toString.toLower.splitOn "." with
  | [name, arrangement] => do pure (← vectorNumber? name, (← arrangements.lookup arrangement).1)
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
    let numbers := regs.map (·.1)
    unless numbers.zip (numbers.drop 1) |>.all (fun (a, b) => b == (a + 1) % 32) do
      throw s!"registers not consecutive {t}"
    pure (numbers, bytes)

def isVecOperand (text : String) : Bool :=
  let t := text.trimAscii.toString.toLower
  t.startsWith "{" || (vecScalarReg t).isSome ||
    (match t.toList with
      | 'v' :: rest => rest.head?.any Char.isDigit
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

def vecLoadMnemonics : List String := ["ldr", "ldur", "ldp", "ld1", "ld2", "ld3", "ld4"]

def vecMemory (mnemonic : String) : Option Bool :=
  if vecLoadMnemonics.contains mnemonic then some false
  else if vecLoadMnemonics.any (fun load => "st" ++ (load.drop 2).toString == mnemonic) then some true
  else none

def listElemBytes (text : String) : Option Nat :=
  let body := text.trimAscii.toString.replace "{" "" |>.replace "}" ""
  match ((body.splitOn ",").head!.splitOn "-").head!.splitOn "." with
  | [_, arrangement] => elemBytes arrangement
  | _ => none

def laneChunk (text : String) : Option Chunk :=
  match text.trimAscii.toString.splitOn "}" with
  | [reg, lane] => do
    let lane := lane.trimAscii.toString
    unless lane.startsWith "[" && lane.endsWith "]" do none
    let index ← ((lane.drop 1).dropEnd 1).toString.toNat?
    let [name, arrangement] := (reg.replace "{" "").trimAscii.toString.toLower.splitOn "." | none
    let n ← vectorNumber? name
    let e ← elemBytes arrangement
    if 8 * e * (index + 1) ≤ 128 then some ⟨n, 0, 8 * e * index, e⟩ else none
  | _ => none

def structureList (mnemonic first : String) : P (List Nat × Nat × Nat) := do
  let (regs, regBytes) ← vecList first
  let some e := listElemBytes first | throw s!"bad arrangement {first}"
  unless regs.length == ((mnemonic.drop 2).take 1).toString.toNat! do
    throw s!"wrong register count {first}"
  pure (regs, regBytes, e)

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
    let (regs, regBytes, e) ← structureList mnemonic first
    let cs := (List.range (regBytes / e)).flatMap fun i =>
      regs.zipIdx.map fun (r, k) => (⟨r, (i * regs.length + k) * e, 8 * e * i, e⟩ : Chunk)
    let a ← address rest
    pure (some (if mnemonic.startsWith "st" then .vecStoreElems cs a else .vecLoadElems regs cs a))
  | "ld1r", first :: rest | "ld2r", first :: rest | "ld3r", first :: rest | "ld4r", first :: rest =>
    let (regs, regBytes, e) ← structureList mnemonic first
    let cs := regs.zipIdx.flatMap fun (r, k) =>
      (List.range (regBytes / e)).map fun i => (⟨r, k * e, 8 * e * i, e⟩ : Chunk)
    let a ← address rest
    pure (some (.vecLoadElems regs cs a))
  | _, _ => pure none

def vecRegisters (mnemonic first : String) (rest : List String) : P (List Nat × Nat × List String) :=
  match mnemonic, vecScalarReg first, rest with
  | "ld1", _, _ | "st1", _, _ => do let (regs, bytes) ← vecList first; pure (regs, bytes, rest)
  | "ldp", some (a, b), second :: rest | "stp", some (a, b), second :: rest =>
    match vecScalarReg second with
    | some (c, b') => if b == b' then pure ([a, c], b, rest) else throw "mixed pair"
    | none => throw s!"bad pair {first :: second :: rest}"
  | "ldp", _, _ | "stp", _, _ => throw s!"bad pair {first :: rest}"
  | _, some (a, b), _ => pure ([a], b, rest)
  | _, none, _ => throw s!"bad vector register {first}"

def vectorInstruction (mnemonic : String) (ops : List String) : P Instr := do
  if let some i ← elemInstruction mnemonic ops then return i
  match vecMemory mnemonic, ops with
  | some store, first :: rest =>
    let (regs, bytes, rest) ← vecRegisters mnemonic first rest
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

inductive Family where
  | addSub (op : AddSubOp) (setFlags : Bool)
  | compare (op : AddSubOp)
  | negate (setFlags : Bool)
  | addSubCarry (op : AddSubOp) (setFlags : Bool)
  | negateCarry (setFlags : Bool)
  | logical (op : LogicalOp) (setFlags : Bool)
  | condSel (op : CondSelOp)
  | condSet (op : CondSelOp)
  | condUnary (op : CondSelOp)
  | condCmp (negated : Bool)
  | mul (negated : Bool)
  | mulAdd (subtract : Bool)
  | mulHigh (signed : Bool)
  | shift (shift : ShiftType) (registerAmount : Bool)
  | bitfield (signed : Bool)
  | load (bytes : Option Nat) (signed : Bool)
  | store (bytes : Option Nat)
  | branchCond (cond : Cond)

def accessSuffixes : List (String × Option Nat × Bool) :=
  [("", none, false), ("b", some 1, false), ("h", some 2, false),
   ("sb", some 1, true), ("sh", some 2, true), ("sw", some 4, true)]

def families : List (String × Family) :=
  [("add", .addSub .add false), ("adds", .addSub .add true),
   ("sub", .addSub .sub false), ("subs", .addSub .sub true),
   ("cmn", .compare .add), ("cmp", .compare .sub),
   ("neg", .negate false), ("negs", .negate true),
   ("adc", .addSubCarry .add false), ("adcs", .addSubCarry .add true),
   ("sbc", .addSubCarry .sub false), ("sbcs", .addSubCarry .sub true),
   ("ngc", .negateCarry false), ("ngcs", .negateCarry true),
   ("and", .logical .and false), ("ands", .logical .and true), ("orr", .logical .orr false),
   ("eor", .logical .eor false), ("bic", .logical .bic false), ("bics", .logical .bic true),
   ("orn", .logical .orn false), ("eon", .logical .eon false),
   ("csel", .condSel .csel), ("csinc", .condSel .csinc),
   ("csinv", .condSel .csinv), ("csneg", .condSel .csneg),
   ("cset", .condSet .csinc), ("csetm", .condSet .csinv),
   ("cinc", .condUnary .csinc), ("cinv", .condUnary .csinv), ("cneg", .condUnary .csneg),
   ("ccmp", .condCmp false), ("ccmn", .condCmp true),
   ("mul", .mul false), ("mneg", .mul true), ("madd", .mulAdd false), ("msub", .mulAdd true),
   ("umulh", .mulHigh false), ("smulh", .mulHigh true),
   ("ubfx", .bitfield false), ("sbfx", .bitfield true)] ++
  shiftNames.flatMap (fun (name, s) => [(name, .shift s false), (name ++ "v", .shift s true)]) ++
  accessSuffixes.flatMap (fun (suffix, bytes, signed) =>
    [("ldr" ++ suffix, .load bytes signed), ("ldur" ++ suffix, .load bytes signed)]) ++
  (accessSuffixes.filter (!·.2.2)).flatMap (fun (suffix, bytes, _) =>
    [("str" ++ suffix, .store bytes), ("stur" ++ suffix, .store bytes)])

def branchCondition (mnemonic : String) : Option Cond :=
  if mnemonic.startsWith "b." then parseCond (mnemonic.drop 2).toString
  else if mnemonic.length == 3 && mnemonic.startsWith "b" && mnemonic != "bic" then
    parseCond (mnemonic.drop 1).toString
  else none

def family? (mnemonic : String) : Option Family :=
  (families.lookup mnemonic).orElse fun _ => (branchCondition mnemonic).map .branchCond

def labelTarget (labels : String → Option Nat) (name : String) : P Nat :=
  match labels name.trimAscii.toString with
  | some t => pure t
  | none => throw s!"unknown label {name}"

def startsWithImmediate (ops : List String) : Bool := ops.head?.any isImmediate

def gpr2 (rd rn : String) : P (Reg × Nat) := do pure (← gpr rd, (← gpr rn).index)

def gpr3 (rd rn rm : String) : P (Reg × Nat × Nat) := do
  pure (← gpr rd, (← gpr rn).index, (← gpr rm).index)

def instruction (labels : String → Option Nat) (m : String) (ops : List String) : P Instr := do
  if ops.any isVecOperand then return ← vectorInstruction m ops
  let target := labelTarget labels
  match m, family? m, ops with
  | "nop", _, [] => pure .nop
  | "ret", _, [] | "ret", _, ["x30"] => pure .ret
  | "b", _, [l] => pure (.branch (← target l))
  | "cbz", _, [r, l] | "cbnz", _, [r, l] =>
    let r ← gpr r
    pure (.compareBranch (m == "cbnz") r.width r.index (← target l))
  | "tbz", _, [r, b, l] | "tbnz", _, [r, b, l] =>
    pure (.testBranch (m == "tbnz") (← gpr r).index (← immediate b).toNat (← target l))
  | _, some (.addSub op setFlags), rd :: rn :: rest =>
    if startsWithImmediate rest then
      let rd ← if setFlags then gpr rd else gprOrSp rd
      let rn ← gprOrSp rn
      pure (.addSub op setFlags rd.width rd.index rn.index (← operand rd.width rest))
    else if (parseReg rn).any (·.isSp) then
      let rd ← gprOrSp rd
      if setFlags then throw s!"unsupported {m} from sp"
      match ← operand .w64 rest, op with
      | .reg index .lsl amount, .add => pure (.addSpReg rd.index index amount)
      | .reg index .lsl amount, .sub => pure (.subSpReg rd.index index amount)
      | _, _ => throw s!"unsupported operand for {m} from sp"
    else
      let (rd, rn) ← gpr2 rd rn
      pure (.addSub op setFlags rd.width rd.index rn (← operand rd.width rest))
  | _, some (.compare op), rn :: rest =>
    let rn ← if startsWithImmediate rest then gprOrSp rn else gpr rn
    pure (.addSub op true rn.width 31 rn.index (← operand rn.width rest))
  | _, some (.negate setFlags), rd :: rest =>
    let rd ← gpr rd
    pure (.addSub .sub setFlags rd.width rd.index 31 (← operand rd.width rest))
  | _, some (.addSubCarry op setFlags), [rd, rn, rm] =>
    let (rd, rn, rm) ← gpr3 rd rn rm
    pure (.addSubCarry op setFlags rd.width rd.index rn rm)
  | _, some (.negateCarry setFlags), [rd, rm] =>
    let (rd, rm) ← gpr2 rd rm
    pure (.addSubCarry .sub setFlags rd.width rd.index 31 rm)
  | _, some (.logical op setFlags), rd :: rn :: rest =>
    let rd ← if startsWithImmediate rest && !setFlags then gprOrSp rd else gpr rd
    pure (.logical op setFlags rd.width rd.index (← gpr rn).index (← operand rd.width rest))
  | "tst", _, rn :: rest =>
    let rn ← gpr rn
    pure (.logical .and true rn.width 31 rn.index (← operand rn.width rest))
  | "mvn", _, rd :: rest =>
    let rd ← gpr rd
    pure (.logical .orn false rd.width rd.index 31 (← operand rd.width rest))
  | "mov", _, [rd, src] =>
    if isImmediate src then
      let rd ← gpr rd
      pure (.movz rd.width rd.index (natOf (← immediate src) rd.width))
    else
      match parseReg rd, parseReg src with
      | some d, some s =>
        if d.isSp || s.isSp then pure (.addSub .add false d.width d.index s.index (.imm 0))
        else pure (.logical .orr false d.width d.index 31 (.reg s.index .lsl 0))
      | _, _ => throw s!"bad mov {ops}"
  | "movz", _, rd :: rest | "movn", _, rd :: rest =>
    let rd ← gpr rd
    match ← operand rd.width rest with
    | .imm v => pure (.movz rd.width rd.index (if m == "movn" then natOf (-(v : Int) - 1) rd.width else v))
    | _ => throw s!"{m} needs an immediate"
  | "movk", _, [rd, v] =>
    let rd ← gpr rd
    pure (.movk rd.width rd.index (← immediate v).toNat 0)
  | "movk", _, [rd, v, shift] =>
    let rd ← gpr rd
    let (_, amount) ← parseShift shift
    pure (.movk rd.width rd.index (← immediate v).toNat amount)
  | _, some (.condSel op), [rd, rn, rm, c] =>
    let (rd, rn, rm) ← gpr3 rd rn rm
    pure (.condSel op rd.width rd.index rn rm (← cond c))
  | _, some (.condSet op), [rd, c] =>
    let rd ← gpr rd
    pure (.condSel op rd.width rd.index 31 31 (← cond c).invert)
  | _, some (.condUnary op), [rd, rn, c] =>
    let (rd, rn) ← gpr2 rd rn
    pure (.condSel op rd.width rd.index rn rn (← cond c).invert)
  | _, some (.condCmp negated), [rn, op, nzcv, c] =>
    let rn ← gpr rn
    pure (.condCmp negated rn.width rn.index (← operand rn.width [op]) (← immediate nzcv).toNat (← cond c))
  | _, some (.mul negated), [rd, rn, rm] =>
    let (rd, rn, rm) ← gpr3 rd rn rm
    pure (.mulAdd negated rd.width rd.index rn rm 31)
  | _, some (.mulAdd subtract), [rd, rn, rm, ra] =>
    let (rd, rn, rm) ← gpr3 rd rn rm
    pure (.mulAdd subtract rd.width rd.index rn rm (← gpr ra).index)
  | _, some (.mulHigh signed), [rd, rn, rm] =>
    let (rd, rn, rm) ← gpr3 rd rn rm
    pure (.mulHigh signed rd.index rn rm)
  | "rev", _, [rd, rn] | "rev16", _, [rd, rn] =>
    let (rd, rn) ← gpr2 rd rn
    pure (.reverseBytes (if m == "rev" then rd.width.bytes else 2) rd.width rd.index rn)
  | "rev32", _, [rd, rn] =>
    let rd ← gpr rd
    if rd.width = .w32 then throw "rev32 needs an x register"
    pure (.reverseBytes 4 rd.width rd.index (← gpr rn).index)
  | "rbit", _, [rd, rn] =>
    let (rd, rn) ← gpr2 rd rn
    pure (.reverseBits rd.width rd.index rn)
  | "clz", _, [rd, rn] =>
    let (rd, rn) ← gpr2 rd rn
    pure (.countLeadingZeros rd.width rd.index rn)
  | _, some (.shift shift registerAmount), [rd, rn, amount] =>
    let (rd, rn) ← gpr2 rd rn
    if isImmediate amount && !registerAmount then
      let k := (← immediate amount).toNat
      if k ≥ rd.width.bits then throw s!"shift {k} out of range"
      pure (.logical .orr false rd.width rd.index 31 (.reg rn shift k))
    else pure (.shiftVar shift rd.width rd.index rn (← gpr amount).index)
  | _, some (.bitfield signed), [rd, rn, lsb, width] =>
    let rd ← gpr rd
    let lsb := (← immediate lsb).toNat
    let width := (← immediate width).toNat
    if width == 0 || lsb + width > rd.width.bits then throw s!"bad bitfield {lsb} {width}"
    pure (.bitfield signed rd.width rd.index (← gpr rn).index lsb width)
  | "extr", _, [rd, rn, rm, lsb] =>
    let (rd, rn, rm) ← gpr3 rd rn rm
    pure (.extr rd.width rd.index rn rm (← immediate lsb).toNat)
  | "ldp", _, rt :: rt2 :: rest | "stp", _, rt :: rt2 :: rest =>
    let (rt, rt2) ← gpr2 rt rt2
    let a ← address rest
    pure (if m == "ldp" then .loadPair rt.width rt.index rt2 a else .storePair rt.width rt.index rt2 a)
  | _, some (.load bytes signed), rt :: rest =>
    let rt ← gpr rt
    pure (.load (bytes.getD rt.width.bytes) signed rt.width rt.index (← address rest))
  | _, some (.store bytes), rt :: rest =>
    let rt ← gpr rt
    pure (.store (bytes.getD rt.width.bytes) rt.index (← address rest))
  | _, some (.branchCond c), [l] => pure (.branchCond c (← target l))
  | _, some (.branchCond _), _ :: _ :: _ => throw s!"bad branch {m} {ops}"
  | _, _, _ => throw s!"unsupported instruction {m} {ops}"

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
  | word :: rest =>
    let pieces := word.trimAscii.toString.splitOn "\t"
    (pieces.head!.toLower, splitOperands (" ".intercalate (pieces.tail ++ rest)))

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

def tableWidths : List (String × Nat) :=
  [(".quad", 8), (".xword", 8), (".dword", 8), (".long", 4), (".word", 4), (".int", 4),
   (".short", 2), (".hword", 2), (".byte", 1)]

def isTableDirective (text : String) : Bool :=
  tableWidths.any fun (d, _) => text == d || text.startsWith (d ++ " ")

def directiveParts (directive : String) : String × String :=
  match directive.trimAscii.toString.splitOn " " with
  | first :: more => (first, " ".intercalate more)
  | [] => ("", "")

def alignmentStep? (directive : String) : P (Option Nat) := do
  let (name, rest) := directiveParts directive
  if name == ".align" || name == ".p2align" then pure (some (2 ^ (← immediate rest).toNat))
  else if name == ".balign" then pure (some (← immediate rest).toNat)
  else pure none

def padding (step offset : Nat) : List UInt8 :=
  List.replicate ((step - offset % step) % step) 0

def dataBytes (directive : String) (offset : Nat) : P (Option (List UInt8)) := do
  let (name, rest) := directiveParts directive
  match tableWidths.lookup name with
  | some w =>
    let values ← (splitOperands rest).mapM fun v => match charLiteral? v with
      | some c => pure c
      | none => immediate v
    pure (some (values.flatMap (littleEndian · w)))
  | none => pure ((← alignmentStep? directive).map (padding · offset))

def alignExponent (directive : String) : P Nat := do
  match ← alignmentStep? directive with
  | some step => pure (if 2 ^ step.log2 = step then step.log2 else 0)
  | none => pure 0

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
    if page && !t.startsWith "#" && !startsWithDigit t then some (t, "") else none
  parts.bind fun (label, addend) =>
    (dataLabels label).map fun base => do
      let extra ← if addend.isEmpty then pure 0 else immediate ("0" ++ addend)
      pure (base + extra)

def dataInstruction? (labels dataLabels : String → Option Nat) (m : String) (ops : List String) :
    Option (P Instr) :=
  match m, ops with
  | "bl", [l] => some (match labels l with
    | some t => pure (.call t)
    | none => throw s!"unknown call target {l}")
  | "adrp", [rd, ref] => (dataReference dataLabels ref true).map fun off => do
    pure (.adrp (← gpr rd).index (← off))
  | "mrs", [rd, reg] => some (do pure (.sysRead (← gpr rd).index s!"mrs {reg}"))
  | "adr", [rd, ref] => (dataLabels ref.trimAscii.toString).map fun off => do
    pure (.adr (← gpr rd).index off)
  | "add", [rd, rn, ref] => (dataReference dataLabels ref false).map fun off => do
    pure (.addPageOffset (← gprOrSp rd).index (← gprOrSp rn).index (← off))
  | _, _ => none

def parse (source : String) : P Parsed := do
  let mut labels : List (String × Nat) := []
  let mut dataLabels : List (String × Nat) := []
  let mut data : Array UInt8 := #[]
  let mut bodies : Array Line := #[]
  let mut inData := false
  let mut dataAlign := 0
  let mut textLabelsSinceBody : List String := []
  let mut textAlignSinceBody : Option Nat := none
  for s in statements source do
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
          data := data ++ ((← dataBytes text data.size).getD []).toArray
          dataAlign := max dataAlign (← alignExponent text)
        else if isTableDirective text then
          if let some k := textAlignSinceBody then
            data := data ++ (padding (2 ^ k) data.size).toArray
            dataAlign := max dataAlign k
            textAlignSinceBody := none
          dataLabels := dataLabels ++ textLabelsSinceBody.map (·, data.size)
          textLabelsSinceBody := []
          data := data ++ ((← dataBytes text data.size).getD []).toArray
        else
          let k ← alignExponent text
          if k > 0 then textAlignSinceBody := some (max k (textAlignSinceBody.getD 0))
      continue
    if inData then continue
    textLabelsSinceBody := []
    textAlignSinceBody := none
    bodies := bodies.push ⟨s.number, text⟩
  let lookup := fun (name : String) => labels.lookup name
  let dataLookup := fun (name : String) => dataLabels.lookup name
  let mut program := #[]
  let mut unsupported := []
  for b in bodies do
    let (m, ops) := mnemonicAndOperands b.text
    match (dataInstruction? lookup dataLookup m ops).getD (instruction lookup m ops) with
    | .ok i => program := program.push i
    | .error e =>
      program := program.push (.unknown b.text)
      unsupported := unsupported ++ [(b.number, s!"{e}: {b.text}")]
  return ⟨program, bodies.map (·.number), labels, dataLabels, data, unsupported, dataAlign⟩

def Parsed.entry (p : Parsed) (symbol : String) : Option Nat :=
  (p.labels.lookup symbol).orElse fun _ => p.labels.lookup ("_" ++ symbol)

end ClamsArm.Parse
