import Burnside.Lift

/-! Concrete table input. The decoding procedure is untrusted: the certificate
is checked on the data *after* decoding. -/
namespace Burnside.PC
open Binary

def parseName (s : String) : Name :=
  let digit (c : Char) : Letter := ⟨(c.toNat-48)%6, Nat.mod_lt _ (by decide)⟩
  match s.toList with
  | [] => .trivial
  | 's'::c::_ => .square (digit c)
  | c::l => .chain (digit c) (l.map digit)

def parse (s : String) : Data × List Sample := Id.run do
  let records := s.splitOn "\n"
  let words := ((records.headD "").splitOn " ").map parseName
  let old := (words.takeWhile (fun w => w.weight < 6)).length
  let mut table := Array.replicate old (#[] : Array Rule)
  let mut slots := #[]
  let mut tests := #[]
  let mut readTests := false
  for t in records.tail do
    if t == "samples" then
      readTests := true
    else
      let row := (t.splitOn " ").map (fun s => s.toNat?.getD 0)
      if readTests then
        match row with
        | [0,a,b,c] => tests := tests.push (Sample.triple a b c)
        | 1::l => tests := tests.push (Sample.power l)
        | _ => pure ()
      else
        match row with
        | j::i::v::l =>
          if v != 0 then slots := slots.push (j,i)
          let r : Rule := ⟨l, if v == 0 then 0 else bit (v-1)⟩
          table := table.modify j (fun a => (a ++ Array.replicate (i-a.size) (default : Rule)).push r)
        | _ => pure ()
  return (⟨⟨old,slots.size,table⟩,words.toArray,slots⟩,tests.toList)

def input := parse (include_str "six.txt")

def accepted : Bool := valid input.1 && full input.1 20000000 input.2

end Burnside.PC
