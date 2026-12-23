-- EN | Read the larger-mask certificates and symmetry hints. Soundness depends on checking the
-- EN | decoded objects.
import ParityScan75
namespace Grid7.Direct.ParityBlock
open Grid7.Direct.Cut
set_option maxHeartbeats 8000000
set_option maxRecDepth 90000
set_option Elab.async false

/-- This is a hint decoder. No property of this parser or of the
    certificate generator is needed by the mathematical theorem. -/
def pos (i : Nat) : Point :=
  ⟨⟨(i/49)%7,by omega⟩,⟨(i/7)%7,by omega⟩,⟨i%7,by omega⟩⟩

def ints (s : String) : List Nat :=
  (s.splitOn " ").map fun w => w.toNat?.getD 0

def readRule (s : String) : Rule :=
  match ints s with
  | w::p::r => ⟨w,p,r.map pos⟩
  | _ => ⟨0,0,[]⟩

def readTree : Nat → List String → Tree × List String
  | 0,_ => (.tip [],[])
  | _+1,[] => (.tip [],[])
  | n+1,s::ss =>
    if s.startsWith "b " then
      let p := pos ((ints s)[1]?.getD 0)
      let a := readTree n ss
      let b := readTree n a.2
      (.fork p a.1 b.1,b.2)
    else if s="x" then (.tip [],ss)
    else (.tip ((s.splitOn ",").map readRule),ss)

def readEntry (s : String) : Entry :=
  match s.splitOn "|" with
  | [] => ⟨[],.tip []⟩
  | h::t => ⟨(ints h).map pos,(readTree 350 t).1⟩

def readHit (s : String) : Hit :=
  match ints s with
  | a::b::t => ⟨a,b,t⟩
  | _ => ⟨0,0,[]⟩

def readAll (data : String) := (data.splitOn "\n").map readEntry
def readHints (data : String) : Table := ((data.splitOn "\n").map readHit).toArray
def checkData (k : Nat) (data aux : String) :=
  entire k (readAll data) (readHints aux)

-- EN | Successful verification bounds the size of the all-odd part.
theorem checkDataSound {k : Nat} {data aux : String} (pass : checkData k data aux=true)
    {s : Sites} (ok : Legal s) (n : 75≤s.length) : (middle s).length < k :=
  boundMiddle pass ok n

#print axioms checkDataSound
end Grid7.Direct.ParityBlock
