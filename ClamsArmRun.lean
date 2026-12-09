import ClamsArm.Run

open ClamsArm

def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList [digits[(b / 16).toNat]!, digits[(b % 16).toNat]!]

def parseHex (text : String) : Option (List UInt8) :=
  let cs := text.toList
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | h :: l :: rest => do
      let v := 16 * (← digit h) + (← digit l)
      return v.toUInt8 :: (← go rest)
    | _ => none
  go cs

def main (args : List String) : IO UInt32 := do
  match args with
  | file :: symbol :: inputs =>
    let buffers := inputs.filter (!·.startsWith "#")
    let scalars := (inputs.filter (·.startsWith "#")).map fun t => (t.drop 1).toString.toNat!
    let source ← IO.FS.readFile file
    match Parse.parse source with
    | .error e => IO.eprintln e; return 2
    | .ok parsed =>
      for (line, problem) in parsed.unsupported do IO.eprintln s!"unsupported line {line}: {problem}"
      let some entry := parsed.entry symbol | IO.eprintln s!"no symbol {symbol}"; return 2
      let some bufs := buffers.mapM parseHex | IO.eprintln "bad hex"; return 2
      let s := initialState entry parsed.data bufs scalars
      match runToReturn parsed.program 1000000 s with
      | none => IO.eprintln "did not return"; return 1
      | some final =>
        for k in [0:bufs.length] do
          IO.println (String.join ((readBuffer final k bufs[k]!.length).map hexByte))
        IO.println s!"x0=0x{(final.x 0).toHex}"
        return 0
  | _ => IO.eprintln "usage: clams-arm-run FILE SYMBOL HEX... #SCALAR..."; return 2
