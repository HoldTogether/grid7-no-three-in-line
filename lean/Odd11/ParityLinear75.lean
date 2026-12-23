-- EN | Nonnegative integer weights turn capacity constraints into an upper bound for all
-- EN | extensions.
import ParityBlock75
import DirectCuts
namespace Grid7.Direct.ParityBlock
open Grid7.Direct.Cut
set_option maxHeartbeats 7000000
set_option maxRecDepth 45000
set_option Elab.async false

def weight (f : Point → Nat) (s : Sites) := (s.map f).sum

theorem dropWeight {p : Point} {s : Sites} (f : Point → Nat) (h : p∈s) :
    weight f s = f p + weight f (s.erase p) := by
  induction s with
  | nil => contradiction
  | cons x u ih =>
    by_cases e : x=p
    · subst x
      simp [weight]
    have z:=ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    rw [List.erase_cons_tail (by simpa using e)]
    simp only [weight,List.map_cons,List.sum_cons] at *
    omega

theorem weightMono {s t : Sites} (f : Point → Nat) (d : s.Nodup) (h : s ⊆ t) :
    weight f s ≤ weight f t := by
  induction s generalizing t with
  | nil => simp [weight]
  | cons x s ih =>
    obtain ⟨o,nd⟩:=List.nodup_cons.mp d
    have hx : x∈t := h (.head _)
    have sub : s ⊆ t.erase x := by
      intro y hy
      have ne : y≠x := fun e=>o (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (h (.tail _ hy))
    rw [dropWeight f hx]
    exact Nat.add_le_add_left (ih nd sub) _

def slack (k : Nat) (W : Rules) (p : Point) : Nat := k-fee W p
def over (k : Nat) (W : Rules) (p : Point) : Nat := fee W p-k

theorem balance (k : Nat) (W : Rules) (v : Sites) :
    tally W v + weight (slack k W) v = k*v.length + weight (over k W) v := by
  induction v with
  | nil => simp [tally,weight]
  | cons x s ih =>
    unfold tally weight at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one,
      slack,over] at *
    omega

/-- A leaf is certified with integer weights only. A is the odd block, Y
    the other points forced in, R the undecided points. -/
-- EN | Keep the signed correction on selected points. An optional point contributes at most the
-- EN | positive part of its correction.
theorem linearLeaf {A Y R : Sites} {k n : Nat} {W : Rules}
    (d : Y.Nodup) (rules : W.all (Rule.valid A)=true)
    (cut : k*A.length + k*Y.length + budget W + weight (slack k W) R <
        k*n + tally W Y)
    (s : Sites) (ok : Legal s) (sub : A ⊆ s)
    (take : Y ⊆ s.filter (fun p => decide (p∉A)))
    (bounds : s.filter (fun p => decide (p∉A)) ⊆ Y++R) : s.length < n := by
  let v := s.filter (fun p => decide (p∉A))
  have vs : v ⊆ s := fun _ h => (List.mem_filter.mp h).1
  have nd : v.Nodup := ok.1.filter _
  have part : s ⊆ A++v := by
    intro x h
    by_cases a : x∈A
    · exact List.mem_append.mpr (.inl a)
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨h,decide_eq_true a⟩))
  have q:=Nat.mul_le_mul_left k (ok.1.length_le_of_subset part)
  rw [List.length_append,Nat.mul_add] at q
  have z:=tallyBound ok sub nd vs rules
  have u : weight (over k W) Y ≤ weight (over k W) v := weightMono _ d take
  have j : weight (slack k W) v ≤ weight (slack k W) Y + weight (slack k W) R := by
    have h:=weightMono (slack k W) nd bounds
    simpa only [weight,List.map_append,List.sum_append] using h
  have b:=balance k W v
  have c:=balance k W Y
  apply Nat.lt_of_not_ge
  intro ge
  have g:=Nat.mul_le_mul_left k ge
  omega

#print axioms weightMono
#print axioms balance
#print axioms linearLeaf
end Grid7.Direct.ParityBlock
