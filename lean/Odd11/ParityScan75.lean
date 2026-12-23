-- EN | Enumerate odd masks recursively. The soundness argument follows any proposed legal
-- EN | completion through the scan.
import ParityMatch75
namespace Grid7.Direct.ParityBlock
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
set_option Elab.async false

/-- Neither the coverage table nor its order is assumed. At each node
    the only shortcuts are too few remaining sites, and collinearity. -/
def scan (v : List Entry) (t : Table) (k : Nat) : Sites → Sites → Bool
  | a,[] => decide (a.length<k) || matching v t a
  | a,p::r =>
    if a.length + r.length + 1 < k then true
    else (scan v t k a r && (!safe p a || scan v t k (p::a) r))

theorem scanSound {v : List Entry} {t : Table} {k : Nat} {s : Sites}
    (paid : v.all Entry.accept=true) (ok : Legal s) (many : k≤(middle s).length)
    (a r : Sites) (run : scan v t k a r=true)
    (nd : a.Nodup) (inc : a ⊆ middle s) (all : middle s ⊆ a++r) : s.length<75 := by
  have dm : (middle s).Nodup := ok.1.filter _
  have src : middle s ⊆ s := fun _ h=>(middleMem.mp h).1
  induction r generalizing a with
  | nil =>
    rw [List.append_nil] at all
    have enough:=dm.length_le_of_subset all
    have h : ¬ a.length<k := by omega
    have hit : matching v t a=true := by simpa [scan,h] using run
    exact matchingSound paid hit s ok (fun _=>⟨fun u=>inc u,fun u=>all u⟩)
  | cons p r ih =>
    have length:=dm.length_le_of_subset all
    rw [List.length_append,List.length_cons] at length
    have large : ¬a.length + r.length + 1 < k := by omega
    rw [scan,ite_eq_right large] at run
    obtain ⟨l,w⟩:=Bool.and_eq_true_iff.mp run
    by_cases h : p ∈ middle s ∧ p∉a
    · have sub : p::a ⊆ middle s := List.cons_subset.mpr ⟨h.1,inc⟩
      have nd1 := List.nodup_cons.mpr ⟨h.2,nd⟩
      have test : safe p a=true :=
        (safe_iff (ok.of_subset nd (fun _ x=>src (inc x)))).mpr
          (ok.of_subset nd1 (fun _ x=>src (sub x)))
      rw [test] at w
      apply ih (p::a) (by simpa using w) nd1 sub
      intro x hx
      rcases List.mem_append.mp (all hx) with ha|hr
      · exact List.mem_append.mpr (.inl (.tail _ ha))
      rcases List.mem_cons.mp hr with eq|b
      · exact List.mem_append.mpr (.inl (List.mem_cons.mpr (.inl eq)))
      exact List.mem_append.mpr (.inr b)
    apply ih a l nd inc
    intro x hx
    rcases List.mem_append.mp (all hx) with ha|hr
    · exact List.mem_append.mpr (.inl ha)
    rcases List.mem_cons.mp hr with eq|b
    · subst x
      exact List.mem_append.mpr (.inl (Classical.byContradiction (fun e=>h ⟨hx,e⟩)))
    exact List.mem_append.mpr (.inr b)

def entire (k : Nat) (v : List Entry) (t : Table) :=
  v.all Entry.accept && scan v t k [] (middle box)

theorem boundMiddle {v : List Entry} {t : Table} {k : Nat}
    (checked : entire k v t=true) {s : Sites} (ok : Legal s) (n : 75≤s.length) :
    (middle s).length < k := by
  obtain ⟨paid,run⟩:=Bool.and_eq_true_iff.mp checked
  apply Nat.lt_of_not_ge
  intro q
  have sub : middle s ⊆ [] ++ middle box := by
    intro x hx
    exact middleMem.mpr ⟨in_box x,(middleMem.mp hx).2⟩
  exact Nat.not_lt_of_ge n (scanSound paid ok q [] (middle box) run (by simp) (by simp) sub)

#print axioms scanSound
#print axioms boundMiddle
end Grid7.Direct.ParityBlock
