-- EN | Accumulate weighted row contributions in arrays. The proofs connect indexed updates to
-- EN | the mathematical integer bound.
import ParityRead75
namespace Grid7.Direct.ParityBlock.Compact
open Grid7.Direct.Cut
set_option maxHeartbeats 8000000
set_option maxRecDepth 66000
set_option Elab.async false

def ix (p : Point) : Nat := 49*p.x.val+7*p.y.val+p.z.val

theorem below (p : Point) : ix p<343 := by unfold ix; omega
theorem ixInj {p q : Point} (h : ix p=ix q) : p=q := by
  unfold ix at h
  have x : p.x.val=q.x.val := by omega
  have y : p.y.val=q.y.val := by omega
  have z : p.z.val=q.z.val := by omega
  cases p; cases q
  simp only at x y z
  simp [Fin.ext x,Fin.ext y,Fin.ext z]

abbrev Tills := Array Nat
def readFee (t : Tills) (p : Point) := t[ix p]?.getD 0

def spend (w : Nat) : Sites → Tills → Tills
  | [],t => t
  | p::r,t => spend w r (t.modify (ix p) (·+w))

theorem spendSize (w : Nat) (r : Sites) (t : Tills) :
    (spend w r t).size=t.size := by
  induction r generalizing t with
  | nil => rfl
  | cons p r ih => rw [spend,ih,Array.size_modify]

theorem readBump (w : Nat) (p q : Point) {t : Tills} (h : t.size=343) :
    readFee (t.modify (ix p) (·+w)) q = readFee t q + if q=p then w else 0 := by
  unfold readFee
  rw [Array.getElem?_modify]
  by_cases a : q=p
  · subst q
    rw [Array.getElem?_eq_getElem (show ix p<t.size by rw [h]; exact below _)]
    simp
  · have n : ix p≠ix q:=fun e=>a (ixInj e.symm)
    simp [n,a]

theorem readSpend {s : Sites} {t : Tills} (h : t.size=343) (d : s.Nodup)
    (w : Nat) (p : Point) :
    readFee (spend w s t) p=readFee t p + if p∈s then w else 0 := by
  induction s generalizing t with
  | nil => simp [spend]
  | cons q r ih =>
    obtain ⟨no,nd⟩:=List.nodup_cons.mp d
    rw [spend,ih (by rw [Array.size_modify,h]) nd,readBump w q p h]
    by_cases a : p=q
    · subst p
      simp [no]
    simp [a]

abbrev Bank := Array Rule

def allowed (A : Sites) (b : Bank) :=
  b.toList.all fun r=> r.valid A && decide r.members.Nodup

structure Account where
  till : Tills
  price : Nat

def blank : Account := ⟨Array.replicate 343 0,0⟩

def loadRow (s : Account) (r : Rule) (w : Nat) : Account :=
  ⟨spend w r.members s.till, s.price+w*r.cost⟩

def post (b : Bank) (s : Account) (z : Nat) :=
  match b[z%b.size]? with
  | none => s
  | some r => loadRow s r (z/b.size)

def collect (b : Bank) : List Nat → Account → Account
  | [],s => s
  | z::v,s => collect b v (post b s z)

def TrueBill (A : Sites) (s : Account) : Prop :=
  s.till.size=343 ∧ ∃ w : Rules, w.all (Rule.valid A)=true ∧ s.price=budget w ∧ readFee s.till=fee w

theorem zeroBill (A : Sites) : TrueBill A blank := by
  refine ⟨by simp [blank],[],rfl,rfl,?_⟩
  funext p
  simp [readFee,blank,below,fee]

theorem honestPost {b : Bank} {A : Sites} (good : allowed A b=true)
    {s : Account} (h : TrueBill A s) (z : Nat) : TrueBill A (post b s z) := by
  unfold post
  split
  · exact h
  rename_i r hr
  have mem : r∈b.toList := List.mem_of_getElem? (by rw [Array.getElem?_toList];exact hr)
  obtain ⟨pass,nd⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp good r mem)
  have d:=of_decide_eq_true nd
  obtain ⟨sz,t,v,x,y⟩:=h
  let w:=z/b.size
  let u : Rule:=⟨w,r.cost,r.members⟩
  refine ⟨by simp only [loadRow,spendSize,sz],u::t,?_,?_,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨pass,v⟩
  · simp only [loadRow,x,budget,u,w,Nat.add_comm]
  · funext p
    change readFee (spend w r.members s.till) p=fee (u::t) p
    rw [readSpend sz d,y,fee,Nat.add_comm]

theorem collectSound {b : Bank} {A : Sites} (good : allowed A b=true)
    (xs : List Nat) (s : Account) (h : TrueBill A s) : TrueBill A (collect b xs s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (honestPost good h x)

def finish (n y : Nat) (Y R : Sites) (a : Account) : Bool :=
  decide (unit*n+unit*y+a.price+weight (fun p=>unit-readFee a.till p) R <
    unit*75+weight (readFee a.till) Y)

-- EN | Convert the final numerical test to the underlying bound on completions.
theorem finishSound {A Y R s : Sites} {b : Bank} {xs : List Nat}
    (good : allowed A b=true)
    (done : finish A.length Y.length Y R (collect b xs blank)=true)
    (ok : Legal s) (sub : A ⊆ s) (d : Y.Nodup)
    (take : Y ⊆ s.filter (fun p=>decide (p∉A)))
    (bounds : s.filter (fun p=>decide (p∉A)) ⊆ Y++R) : s.length<75 := by
  obtain ⟨_,w,v,x,y⟩:=collectSound good xs blank (zeroBill A)
  unfold finish at done
  rw [x,y] at done
  exact linearLeaf (k:=unit) d v (of_decide_eq_true done) s ok sub take bounds

#print axioms collectSound
#print axioms finishSound
end Grid7.Direct.ParityBlock.Compact
