-- EN | Transfer an exclusion along a checked cube symmetry. The image of an odd mask must match
-- EN | the target as a set.
import ParityTree75
import ParityMove75
namespace Grid7.Direct.ParityBlock
open Grid7.Direct.Cut
set_option maxHeartbeats 7500000
set_option maxRecDepth 50000
set_option Elab.async false

structure Hit where
  code : Nat
  idx : Nat
  step : List Nat

abbrev Table := Array Hit

/-- The search key is used only for speed. A hit is always checked by
    comparing the actual transformed anchor to the record. -/
def pointCode (p : Point) := 9*(p.x.val/2)+3*(p.y.val/2)+p.z.val/2
def code (s : Sites) : Nat := (s.map fun p => 2^pointCode p).sum

def lookup (t : Table) (c : Nat) : Nat → Nat → Nat → Option Hit
  | 0,_,_ => none
  | n+1,l,r =>
    if l≥r then none else
    let j:=(l+r)/2
    match t[j]? with
    | none => none
    | some h =>
      if h.code=c then some h
      else if h.code<c then lookup t c n (j+1) r
      else lookup t c n l j

def coincide (x y : Sites) := x.all (fun p=>y.contains p) && y.all (fun p=>x.contains p)

theorem coincideSound {x y : Sites} (h : coincide x y=true) : Same x y := by
  obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp h
  intro p
  exact ⟨fun hx => by simpa using List.all_eq_true.mp l p hx,
    fun hy => by simpa using List.all_eq_true.mp r p hy⟩

def matching (v : List Entry) (t : Table) (s : Sites) : Bool :=
  match lookup t (code s) 32 0 t.size with
  | none => false
  | some h =>
    match v[h.idx]? with
    | none => false
    | some e => coincide e.anchor (move h.step s)

theorem moveSame (w : List Nat) {a b : Sites} (u : Same a b) :
    Same (move w a) (move w b) := by
  induction w generalizing a b with
  | nil => exact u
  | cons i w ih =>
    apply ih
    intro p
    unfold Same at u
    simp only [List.mem_map,u]

def Excludes (a : Sites) : Prop :=
  ∀ s : Sites, Legal s → Same a (middle s) → s.length<75

-- EN | An accepted match gives the required exclusion of the original mask.
theorem matchingSound {v : List Entry} {t : Table} {a : Sites}
    (checked : v.all Entry.accept=true) (h : matching v t a=true) : Excludes a := by
  unfold matching at h
  split at h
  · contradiction
  rename_i p _
  split at h
  · contradiction
  rename_i e he
  have mem:=List.mem_of_getElem? he
  have eq:=coincideSound h
  intro s ok same
  obtain ⟨leg,len,m⟩:=moveOk p.step s ok
  have mt:=moveSame p.step same
  rw [←len]
  apply entrySound (List.all_eq_true.mp checked e mem) leg
  intro x
  rw [m]
  exact (eq x).trans (mt x)

#print axioms coincideSound
#print axioms moveSame
#print axioms matchingSound
end Grid7.Direct.ParityBlock
