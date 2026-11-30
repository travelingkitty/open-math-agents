import ProthReplayCorrect

-- Fixed-width halves keep conversion linear per tree level for long residues.
private def hexDigits : Nat → Nat → List Char → List Char
  | 0, x, tail => Nat.digitChar x :: tail
  | depth+1, x, tail =>
    let bits := 4 <<< depth
    let right := x &&& ((1 <<< bits)-1)
    hexDigits depth (x >>> bits) (hexDigits depth right tail)

private def asHex (x : Nat) : String :=
  if x = 0 then "0" else
  let width := (x.log2+4)/4
  let depth := if width ≤ 1 then 0 else (width-1).log2+1
  String.ofList ((hexDigits depth x []).dropWhile (· == '0'))

def main (args : List String) : IO Unit := do
  let [ks,ns,bs] := args | throw (IO.userError "expected coefficient exponent block-size")
  let some k := ks.toNat? | throw (IO.userError "bad coefficient")
  let some n := ns.toNat? | throw (IO.userError "bad exponent")
  let some block := bs.toNat? | throw (IO.userError "bad block size")
  unless k>0 && n>0 && block>0 do throw (IO.userError "parameters must be positive")
  let N := (k <<< n)+1
  let mask := (1 <<< n)-1
  let mut x := (3^k) % N
  let mut doneSteps := 0
  let out ← IO.getStdout
  for _ in [:((n-1+block-1)/block)] do
    let count := min block (n-1-doneSteps)
    x := ProthReplay.repeated k n mask N count x
    doneSteps := doneSteps+count
    out.putStrLn s!"{doneSteps} {asHex x}"
    out.flush
  unless x=N-1 do throw (IO.userError "Proth congruence failed at final residue")
