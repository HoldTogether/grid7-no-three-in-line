-- EN | Connect an enumeration of size-twelve masks with the list of orbit representatives.
import CompactRead75
namespace Grid7.Direct.ParityBlock.Compact
set_option maxHeartbeats 8000000
set_option maxRecDepth 68000
set_option Elab.async false

def findAnchor (v : Array Sites) (t : Table) (s : Sites) : Bool :=
  match lookup t (code s) 32 0 t.size with
  | none => false
  | some h =>
    match v[h.idx]? with
    | none => false
    | some e => coincide e (move h.step s)

theorem findSound {v : List Nat} {t : Table} {a : Sites}
    (checked : Excluded v) (h : findAnchor (v.map anchor).toArray t a=true) : Excludes a := by
  unfold findAnchor at h
  split at h
  · contradiction
  rename_i p _
  split at h
  · contradiction
  rename_i e he
  have mem : e∈v.map anchor := by
    simpa using Array.mem_of_getElem? he
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp mem
  have eq:=coincideSound h
  intro s ok same
  obtain ⟨leg,len,m⟩:=moveOk p.step s ok
  have mt:=moveSame p.step same
  rw [←len]
  apply checked i hi _ leg
  intro x
  rw [m]
  exact (eq x).trans (mt x)

def visit (v : Array Sites) (t : Table) (k : Nat) : Sites → Sites → Bool
  | a,[] => decide (a.length≠k) || findAnchor v t a
  | a,p::r =>
    if a.length + r.length + 1 < k ∨ k<a.length then true
    else (visit v t k a r && (!safe p a || visit v t k (p::a) r))

theorem visitSound {v : List Nat} {t : Table} {k : Nat} {s : Sites}
    (paid : Excluded v) (ok : Legal s) (many : k=(middle s).length)
    (a r : Sites) (run : visit (v.map anchor).toArray t k a r=true)
    (nd : a.Nodup) (inc : a ⊆ middle s) (all : middle s ⊆ a++r) : s.length<75 := by
  have dm : (middle s).Nodup := ok.1.filter _
  have src : middle s ⊆ s := fun _ h=>(middleMem.mp h).1
  induction r generalizing a with
  | nil =>
    rw [List.append_nil] at all
    have enough:=dm.length_le_of_subset all
    have count:=nd.length_le_of_subset inc
    have h : a.length=k := by omega
    have hit : findAnchor (v.map anchor).toArray t a=true := by simpa [visit,h] using run
    exact findSound paid hit s ok (fun _=>⟨fun u=>inc u,fun u=>all u⟩)
  | cons p r ih =>
    have length:=dm.length_le_of_subset all
    rw [List.length_append,List.length_cons] at length
    have large : ¬a.length + r.length + 1 < k := by omega
    have count:=nd.length_le_of_subset inc
    have s1 : ¬k<a.length:=by omega
    rw [visit,ite_eq_right (by omega : ¬(a.length + r.length + 1 < k ∨ k<a.length))] at run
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


def verifyCover (l : List Nat) (hints : String) :=
  visit (l.map anchor).toArray (readHints hints) 12 [] (middle box)

-- EN | The checked traversal supplies coverage for arbitrary legal inputs.
theorem coverSound {l : List Nat} {hints : String}
    (good : Excluded l) (cov : verifyCover l hints=true) {s : Sites}
    (ok : Legal s) (big : 75≤s.length) : (middle s).length≠12 := by
  intro c
  have sub : middle s ⊆ [] ++ middle box := by
    intro x hx
    exact middleMem.mpr ⟨in_box x,(middleMem.mp hx).2⟩
  exact Nat.not_lt_of_ge big (visitSound good ok c.symm [] (middle box)
    cov (by simp) (by simp) sub)

#print axioms findSound
#print axioms visitSound
#print axioms coverSound
end Grid7.Direct.ParityBlock.Compact
