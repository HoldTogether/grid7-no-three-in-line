-- EN | Turn the high collision count into a large spread between two residue classes of the
-- EN | same projection.
import EnergyCount75
namespace Grid7.Direct.Energy
open Grid7.Direct.Width
set_option maxHeartbeats 7300000
set_option maxRecDepth 68000
set_option Elab.async false

theorem averageEven {f : Nat → Nat} (l : List Nat) :
    mass l (fun u=>f u%2)%2=mass l f%2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (f p%2+mass l _)%2=(f p+mass l f)%2
    rw [Nat.add_mod,Nat.add_mod (f p) (mass l f),Nat.mod_mod,ih]

theorem slope : ∀ m : Fin 11, ∀ y : Fin 17,
    m.val≤y.val → y.val≤m.val+6 →
    y.val*y.val + m.val*(m.val+6) + (if m.val=8 then 5 else 0)*(y.val%2) ≤
      (2*m.val+6)*y.val := by decide +kernel
theorem ceiling : ∀ m : Fin 11,
    (2*m.val+6)*75≤863+7*(m.val*(m.val+6))+(if m.val=8 then 5 else 0) := by
  decide +kernel

-- EN | Apply a secant bound on an interval of length six. At lower endpoint eight, the parity
-- EN | of the total supplies extra slack.
theorem shortWidth (f : Nat → Nat) (n : mass (List.range 7) f = 75)
    (m : Nat) (thinRange : ∀ i∈List.range 7, m≤f i ∧ f i≤m+6) :
    mass (List.range 7) (fun i=>f i*f i) ≤ 863 := by
  have r : mass (List.range 7) (fun _=>m)≤mass (List.range 7) f :=
    massLe (fun i hi=>(thinRange i hi).1)
  rw [fixedMass,List.length_range,n] at r
  have small : m<11:=by omega
  let k:=if m=8 then 5 else 0
  have a : k≤mass (List.range 7) (fun i=>k*(f i%2)) := by
    have q:=averageEven (f:=f) (List.range 7)
    rw [n] at q
    rw [timesMass]
    exact Nat.le_mul_of_pos_right k (by omega)
  have w : mass (List.range 7) (fun i=>f i*f i+m*(m+6)+k*(f i%2)) ≤
      mass (List.range 7) (fun i=>(2*m+6)*f i) := by
    apply massLe
    intro i hi
    have t:=thinRange i hi
    exact slope ⟨m,small⟩ ⟨f i,by omega⟩ t.1 t.2
  rw [plusMass,plusMass,fixedMass,List.length_range,timesMass (2*m+6),n] at w
  have v : (2*m+6)*75≤863+7*(m*(m+6))+k:=ceiling ⟨m,small⟩
  omega

theorem smallest (l : List Nat) (h : l≠[]) (f : Nat → Nat) :
    ∃ i∈l,∀ j∈l, f i≤f j := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    by_cases z : t=[]
    · subst t; exact ⟨a,by simp,by simp⟩
    obtain ⟨i,u,v⟩:=ih z
    by_cases e : f a≤f i
    · refine ⟨a,.head _,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|r
      · exact Nat.le_refl _
      exact Nat.le_trans e (v j r)
    refine ⟨i,.tail _ u,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|r
    · omega
    exact v j r

def bins (s : Sites) (u : Normal) := hits s (residue u)

-- EN | Both requirements concern the same normal and the same input list.
def Strong (s : Sites) (u : Normal) : Prop :=
  865 ≤ spectrum s u ∧ ∃ i j : Nat, i<7 ∧ j<7 ∧ bins s u i+7≤bins s u j

theorem wide {s : Sites} (n : s.length=75) {u : Normal}
    (h : 865≤spectrum s u) : Strong s u := by
  refine ⟨h,?_⟩
  have r : ∀ p∈s, residue u p < 7:=fun _ _=>Nat.mod_lt _ (by decide)
  obtain ⟨i,a,b⟩:=smallest (List.range 7) (by decide) (bins s u)
  apply Classical.byContradiction
  intro bad
  have narrow : ∀ j∈List.range 7, bins s u i≤bins s u j ∧ bins s u j≤bins s u i+6 := by
    intro j hj
    have w : ¬ bins s u i+7≤bins s u j :=
      fun q=>bad ⟨i,j,List.mem_range.mp a,List.mem_range.mp hj,q⟩
    exact ⟨b j hj,by omega⟩
  have e:=shortWidth (bins s u) ((hist r).trans n) _ narrow
  unfold bins at e
  rw [←squares r] at e
  unfold spectrum at h
  omega

-- EN | This formulation starts with an arbitrary fixed legal set of size 75.
theorem necessary {s : Sites} (good : Legal s) (n : s.length=75) :
    ∃ u∈dense, Strong s u := by
  obtain ⟨u,v,h⟩:=hasBig good n
  exact ⟨u,v,wide n h⟩

theorem reduction : answer75=true ↔
    ∃ u∈dense, ∃ s : Sites, Legal s ∧ s.length=75 ∧ Strong s u := by
  constructor
  · intro ok
    obtain ⟨s,a,b⟩:=yes.mp ok
    obtain ⟨u,v,h⟩:=necessary a b
    exact ⟨u,v,s,a,b,h⟩
  · rintro ⟨_,_,s,a,b,_⟩
    exact yes.mpr ⟨s,a,b⟩

#print axioms shortWidth
#print axioms necessary
#print axioms reduction
end Grid7.Direct.Energy
