-- EN | Decode compact proof trees and verify them with the geometric and arithmetic checker.
import CompactTree75
namespace Grid7.Direct.ParityBlock.Compact
open Grid7.Direct.Cut
set_option maxHeartbeats 8200000
set_option maxRecDepth 65000
set_option Elab.async false

/-- All input data are untrusted. A decode failure can at worst propose
    a different tree. Every tree, even a truncated one, needs a proof. -/
@[inline] def digit (t : ByteArray) (p : Nat) := (t[p]?.getD 33).toNat-33
@[inline] def short (t : ByteArray) (p : Nat) := digit t p*94 + digit t (p+1)
@[inline] def long (t : ByteArray) (p : Nat) :=
  (short t p*94 + digit t (p+2))*8836 + short t (p+3)
@[inline] def point (t : ByteArray) (p : Nat) := pos (short t p)

def charges (t : ByteArray) : Nat → Nat → List Nat → List Nat
  | 0,_,a => a
  | n+1,j,a => charges t n (j+5) (long t j::a)

def dropped (t : ByteArray) : Nat → Nat → Drops → Drops
  | 0,_,a => a
  | n+1,j,a => dropped t n (j+4) ((point t j,point t (j+2))::a)

def points (t : ByteArray) : Nat → Nat → Sites → Sites
  | 0,_,a => a
  | n+1,j,a => points t n (j+2) (point t j::a)

def parseBank (t : ByteArray) : Nat → Nat → Bank → Bank × Nat
  | 0,j,a => (a,j)
  | n+1,j,a =>
    let count:=digit t (j+1)
    let r : Rule:=⟨0,digit t j,points t count (j+2) []⟩
    parseBank t n (j+2+2*count) (a.push r)

def parseTree (t : ByteArray) : Nat → Nat → ProofTree × Nat
  | 0,j => (.conflict,j)
  | n+1,j =>
    if j≥t.size then (.conflict,j) else
    let k:=short t j
    if k=0 then (.conflict,j+2)
    else if k=1 then
      let p:=point t (j+2)
      let count:=short t (j+4)
      let v:=dropped t count (j+6) []
      let a:=parseTree t n (j+6+4*count)
      let b:=parseTree t n a.2
      (.branch p v a.1 b.1,b.2)
    else (.leaf (charges t (k-2) (j+2) []),j+2+5*(k-2))

def anchor (mask : Nat) :=
  (middle box).filter fun p => mask.testBit (pointCode p)

def decodeOne (t : ByteArray) (m i : Nat) : Bool × Nat :=
  let b:=parseBank t (short t i) (i+2) #[]
  let a:=parseTree t 350 b.2
  (testOne (anchor m) b.1 a.1,a.2)

-- EN | Consume one tree per mask and require the final byte offset to equal the input length.
def checkRun (t : ByteArray) : List Nat → Nat → Bool
  | [],j => j==t.size
  | m::l,j =>
     let r:=decodeOne t m j
     r.1 && checkRun t l r.2

def chunk (masks : List Nat) (s : String) := checkRun s.toUTF8 masks 0

def Excluded (l : List Nat) := ∀ i∈l, Excludes (anchor i)

theorem runSound {t : ByteArray} {l : List Nat} {j : Nat}
    (pass : checkRun t l j=true) : Excluded l := by
  induction l generalizing j with
  | nil => intro i h; contradiction
  | cons m l ih =>
    obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp pass
    intro i h
    rcases List.mem_cons.mp h with rfl|w
    · unfold decodeOne at x
      exact testSound x
    exact ih y i w

-- EN | The conclusion applies to every representative listed in this block.
theorem chunkSound {l : List Nat} {s : String} (done : chunk l s=true) :
    Excluded l := runSound (t:=s.toUTF8) (j:=0) done

-- EN | Concatenating the lists combines their universal exclusions.
theorem merge {l r : List Nat} (a : Excluded l) (b : Excluded r) :
    Excluded (l++r) := by
  intro i h
  exact Or.elim (List.mem_append.mp h) (a i) (b i)

#print axioms runSound
#print axioms chunkSound
#print axioms merge
end Grid7.Direct.ParityBlock.Compact
