-- EN | Verify branching proofs for fixed odd masks using geometric constraints and integer leaf
-- EN | bounds.
import ParityLinear75
namespace Grid7.Direct.ParityBlock
open Grid7.Direct.Cut
set_option maxHeartbeats 8500000
set_option maxRecDepth 50000
set_option Elab.async false

abbrev unit : Nat := 262144
inductive Tree where
  | tip : Rules → Tree
  | fork : Point → Tree → Tree → Tree
structure Entry where
  anchor : Sites
  tree : Tree

def room (A Y E : Sites) : Sites :=
  box.filter fun p => decide (colour p≠red ∧ p∉E) && safe p (Y++A)

def boundPass (A Y E : Sites) (w : Rules) : Bool :=
  decide ((Y++A).Nodup) &&
  (!valid (Y++A) ||
    (w.all (Rule.valid A) &&
      decide (unit*A.length + unit*Y.length + budget w +
        weight (slack unit w) (room A Y E) < unit*75 + tally w Y)))

def Tree.accept (A : Sites) : Tree → Sites → Sites → Bool
  | .tip w, Y, E => boundPass A Y E w
  | .fork p l r, Y, E => l.accept A Y (p::E) && r.accept A (p::Y) E

def Entry.accept (e : Entry) : Bool := e.tree.accept e.anchor [] []

def Same (a b : Sites) : Prop := ∀ p, p∈a ↔ p∈b
theorem middleMem {x : Point} {s : Sites} :
    x∈middle s ↔ x∈s ∧ colour x=red := by simp [middle,inside]

-- EN | Every site still needed by a legal extension remains available.
theorem roomCover {A Y E s : Sites} (m : Same A (middle s))
    (sy : Y ⊆ s) (se : ∀ p∈E, p∉s) (nd : (Y++A).Nodup)
    (ok : Legal s) :
    s.filter (fun p => decide (p∉A)) ⊆ Y++room A Y E := by
  intro x h
  obtain ⟨hx,u⟩:=List.mem_filter.mp h
  have out : x∉A := of_decide_eq_true u
  by_cases z : x∈Y
  · exact List.mem_append.mpr (.inl z)
  have outside : x∉Y++A := by simp [z,out]
  have diff : colour x≠red := fun e => out ((m _).mpr (middleMem.mpr ⟨hx,e⟩))
  have no : x∉E := fun e=>se x e hx
  have sub : Y++A ⊆ s := by
    intro p hp
    rcases List.mem_append.mp hp with l|r
    · exact sy l
    exact (middleMem.mp ((m p).mp r)).1
  have a:=ok.of_subset nd (fun _ h=>sub h)
  have add : Legal (x::(Y++A)) := by
    apply ok.of_subset (List.nodup_cons.mpr ⟨outside,nd⟩)
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact hx
    exact sub h
  exact List.mem_append.mpr (.inr (List.mem_filter.mpr
     ⟨in_box x,Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨diff,no⟩,(safe_iff a).mpr add⟩⟩))

theorem boundSound {A Y E s : Sites} {w : Rules}
    (h : boundPass A Y E w=true) (m : Same A (middle s))
    (ok : Legal s) (sy : Y ⊆ s) (se : ∀ p∈E, p∉s) : s.length<75 := by
  have sub : A ⊆ s := fun p h => (middleMem.mp ((m p).mp h)).1
  obtain ⟨d,v⟩:=Bool.and_eq_true_iff.mp h
  have nd : (Y++A).Nodup := of_decide_eq_true d
  have yes : valid (Y++A)=true := valid_iff.mpr (ok.of_subset nd (by
    intro x hx
    rcases List.mem_append.mp hx with l|r
    · exact sy l
    exact sub r))
  rw [yes] at v
  have paid : w.all (Rule.valid A)=true ∧
      unit*A.length + unit*Y.length + budget w + weight (slack unit w) (room A Y E) <
      unit*75 + tally w Y := by simpa using v
  obtain ⟨yd,_,sep⟩:=List.nodup_append.mp nd
  apply linearLeaf yd paid.1 paid.2 s ok sub _ (roomCover m sy se nd ok)
  exact fun p hy => List.mem_filter.mpr ⟨sy hy, decide_eq_true (fun u=>sep _ hy _ u rfl)⟩

-- EN | A completion follows one of the two children at each split.
theorem treeSound {A s : Sites} (m : Same A (middle s)) (ok : Legal s)
    (t : Tree) (Y E : Sites) (h : t.accept A Y E=true) (sy : Y ⊆ s)
    (se : ∀ p∈E, p∉s) : s.length<75 := by
  induction t generalizing Y E with
  | tip w => exact boundSound h m ok sy se
  | fork p l r ih jh =>
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp h
    by_cases u : p∈s
    · exact jh _ _ right (List.cons_subset.mpr ⟨u,sy⟩) se
    apply ih _ _ left sy
    intro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · exact u
    exact se _ e

theorem entrySound {e : Entry} {s : Sites} (pass : e.accept=true)
    (ok : Legal s) (m : Same e.anchor (middle s)) : s.length<75 :=
  treeSound m ok e.tree [] [] pass (by simp) (by simp)

#print axioms roomCover
#print axioms boundSound
#print axioms treeSound
#print axioms entrySound
end Grid7.Direct.ParityBlock
