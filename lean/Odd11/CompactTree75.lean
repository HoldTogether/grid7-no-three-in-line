-- EN | Verify the two children of a split and the geometric witnesses for any extra deletions.
import CompactPay75
namespace Grid7.Direct.ParityBlock.Compact
open Grid7.Direct.Cut
set_option maxHeartbeats 8000000
set_option maxRecDepth 66000
set_option Elab.async false

abbrev Drops := List (Point × Point)

def permits (A Y : Sites) (p : Point) (v : Drops) : Bool :=
  decide (p∉Y ∧ p∉A) && v.all fun e => blocked e.1 p e.2 && decide (e.2∈Y ∨ e.2∈A)

def discard (p : Point) (v : Drops) (R : Sites) :=
  let fees := spend 1 (p :: v.map Prod.fst) blank.till
  R.filter fun x => readFee fees x == 0

theorem untouched {s : Sites} {p : Point} (h : p∉s) (a : Tills) (n : a.size=343) :
    readFee (spend 1 s a) p=readFee a p := by
  induction s generalizing a with
  | nil => rfl
  | cons q s ih =>
    obtain ⟨e,z⟩:=not_or.mp (mt List.mem_cons.mpr h)
    rw [spend,ih z _ (by rw [Array.size_modify,n]),readBump _ _ _ n,ite_eq_right e,Nat.add_zero]

variable {A Y R s : Sites} {p : Point} {v : Drops}

theorem keepOthers (good : permits A Y p v=true) (ok : Legal s)
    (sub : A ⊆ s) (sy : Y ⊆ s) (on : p∈s)
    (x : Point) (hx : x∈s) (out : x≠p) (r : x∈R) : x∈discard p v R := by
  have bad : x∉p::v.map Prod.fst := by
    intro h
    obtain ⟨e,he,eq⟩:=List.mem_map.mp ((List.mem_cons.mp h).resolve_left out)
    have u:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 e he)
    have a : e.2∈s:=Or.elim (of_decide_eq_true u.2) (fun j=>sy j) (fun j=>sub j)
    exact avoid ok (eq.symm ▸ hx) on a u.1
  apply List.mem_filter.mpr
  refine ⟨r,?_⟩
  rw [untouched bad _ (by simp [blank])]
  simp [readFee,blank,below]

inductive ProofTree where
  | leaf : List Nat → ProofTree
  | branch : Point → Drops → ProofTree → ProofTree → ProofTree
  | conflict : ProofTree

def ProofTree.check (A : Sites) (b : Bank) : ProofTree → Sites → Sites → Bool
  | .leaf xs,Y,R => finish A.length Y.length Y R (collect b xs blank)
  | .conflict,Y,_ => decide (Y++A).Nodup && !valid (Y++A)
  | .branch p v t u,Y,R =>
    permits A Y p v && t.check A b Y (R.erase p) &&
      u.check A b (p::Y) (discard p v R)

-- EN | Each legal completion survives on the appropriate side of a verified split.
theorem checkSound {b : Bank} (ok : Legal s) (sub : A ⊆ s)
    (good : allowed A b=true) (t : ProofTree)
    (done : t.check A b Y R=true) (d : Y.Nodup)
    (take : Y ⊆ s.filter (fun p=>decide (p∉A)))
    (bounds : s.filter (fun p=>decide (p∉A)) ⊆ Y++R) : s.length<75 := by
  induction t generalizing Y R with
  | leaf xs => exact finishSound (xs:=xs) good done ok sub d take bounds
  | conflict =>
    obtain ⟨nd,f⟩:=Bool.and_eq_true_iff.mp done
    have a : Legal (Y++A) := by
      apply ok.of_subset (of_decide_eq_true nd)
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact (List.mem_filter.mp (take h)).1
      exact sub h
    simp [valid_iff.mpr a] at f
  | branch p v t u ih jh =>
    obtain ⟨w,b⟩:=Bool.and_eq_true_iff.mp done
    obtain ⟨a,l⟩:=Bool.and_eq_true_iff.mp w
    by_cases z : p∈s
    · have e : p∉Y ∧ p∉A:=of_decide_eq_true (Bool.and_eq_true_iff.mp a).1
      have sy : Y ⊆ s:=fun _ h=>(List.mem_filter.mp (take h)).1
      apply jh b (List.nodup_cons.mpr ⟨e.1,d⟩)
      · exact List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨z,decide_eq_true e.2⟩,take⟩
      intro x hx
      by_cases eq : x=p
      · subst x
        exact .head _
      apply List.Mem.tail
      rcases List.mem_append.mp (bounds hx) with h|h
      · exact List.mem_append.mpr (.inl h)
      exact List.mem_append.mpr (.inr (keepOthers a ok sub sy z x (List.mem_filter.mp hx).1 eq h))
    apply ih l d take
    intro x hx
    rcases List.mem_append.mp (bounds hx) with h|h
    · exact List.mem_append.mpr (.inl h)
    have ne : x≠p:=fun y=>z (y ▸ (List.mem_filter.mp hx).1)
    exact List.mem_append.mpr (.inr ((List.mem_erase_of_ne ne).mpr h))

def testOne (A : Sites) (b : Bank) (t : ProofTree) :=
  decide A.Nodup && allowed A b && t.check A b [] (room A [] [])

-- EN | This is the interface between a checked tree and a mathematical exclusion.
theorem testSound {b : Bank} {t : ProofTree} (h : testOne A b t=true) : Excludes A := by
  obtain ⟨v,w⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨d,g⟩:=Bool.and_eq_true_iff.mp v
  intro s ok m
  have sub : A ⊆ s:=fun x hx=>(middleMem.mp ((m x).mp hx)).1
  exact checkSound ok sub g t w (by simp) (by simp)
    (roomCover (Y:=[]) (E:=[]) m (by simp) (by simp) (of_decide_eq_true d) ok)

#print axioms keepOthers
#print axioms checkSound
#print axioms testSound
end Grid7.Direct.ParityBlock.Compact
