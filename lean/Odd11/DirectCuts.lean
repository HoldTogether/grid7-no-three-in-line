-- EN | Basic geometric conflicts and a sound branching rule for partial selections.
import Direct75

namespace Grid7.Direct.Cut
set_option maxHeartbeats 5500000
set_option maxRecDepth 196608
set_option Elab.async false

abbrev Pts := List Point


def blocked (p q r : Point) : Bool :=
  decide (p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ Collinear p q r)

def clash (A : Pts) (p q : Point) : Bool :=
  A.any (fun r => blocked p q r)

def mutex (A X : Pts) : Bool :=
  X.all fun p => X.all fun q => decide (p=q) || clash A p q

def line (v : Pts) : Bool :=
  v.all fun a => v.all fun b => v.all fun c =>
    decide (a=b ∨ a=c ∨ b=c ∨ Collinear a b c)

structure Rule where
  weight : Nat
  cost : Nat
  members : Pts

def Rule.valid (A : Pts) (r : Rule) : Bool :=
  (r.cost == 1 && mutex A r.members) || (r.cost == 2 && line r.members)

def within (s u : Pts) := s.filter (fun p => decide (p ∈ u))
theorem memWithin {s u : Pts} {x : Point} : x ∈ within s u ↔ x ∈ s ∧ x ∈ u := by
  simp [within]

theorem ndWithin {s : Pts} (h : s.Nodup) (u : Pts) : (within s u).Nodup :=
  h.filter _

theorem splitWithin {s A u : Pts} (nd : s.Nodup) (sub : s ⊆ A++u) :
    s.length ≤ A.length+(within s u).length := by
  have e : s ⊆ A++within s u := by
    intro p hp
    apply List.mem_append.mpr
    rcases List.mem_append.mp (sub hp) with m|m
    · exact Or.inl m
    · exact Or.inr (memWithin.mpr ⟨hp,m⟩)
  simpa using nd.length_le_of_subset e

theorem avoid {s : Pts} (good : Legal s) {p q r : Point}
    (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) (u : blocked p q r = true) : False := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true u
  exact good.2 _ hp _ hq _ hr a b c d

theorem mutexBound {s A X : Pts} (good : Legal s) (sub : A ⊆ s)
    (ok : mutex A X = true) : (within s X).length ≤ 1 := by
  have pair : ∀ p ∈ within s X, ∀ q ∈ within s X, p=q := by
    intro p hp q hq
    obtain ⟨ps,px⟩ := memWithin.mp hp
    obtain ⟨qs,qx⟩ := memWithin.mp hq
    have eq := List.all_eq_true.mp (List.all_eq_true.mp ok p px) q qx
    rcases Bool.or_eq_true_iff.mp eq with e|c
    · exact of_decide_eq_true e
    · obtain ⟨r,ar,t⟩ := List.any_eq_true.mp c
      exact False.elim (avoid good ps qs (sub ar) t)
  have nd := ndWithin good.1 X
  generalize within s X = v at pair nd ⊢
  match v with
  | [] => decide
  | p::t =>
    have m := nd.length_le_of_subset (show p::t ⊆ [p] by
      intro q h
      exact List.mem_singleton.mpr (pair q h p (by simp)))
    exact m

theorem lineBound {s X : Pts} (good : Legal s) (ok : line X = true) :
    (within s X).length ≤ 2 := by
  have h : ∀ a ∈ within s X, ∀ b ∈ within s X, ∀ c ∈ within s X,
      a ≠ b → a ≠ c → b ≠ c → False := by
    intro a ha b hb c hc ab ac bc
    obtain ⟨as',ax⟩ := memWithin.mp ha
    obtain ⟨bs',bx⟩ := memWithin.mp hb
    obtain ⟨cs',cx⟩ := memWithin.mp hc
    have yes : a=b ∨ a=c ∨ b=c ∨ Collinear a b c :=
      of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp (List.all_eq_true.mp ok a ax) b bx) c cx)
    exact good.2 a as' b bs' c cs' ab ac bc
      (((yes.resolve_left ab).resolve_left ac).resolve_left bc)
  have nd := ndWithin good.1 X
  generalize within s X = v at nd h ⊢
  match v with
  | [] | [_] | [_,_] => simp
  | a::b::c::w =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    exact False.elim (h a (by simp) b (by simp) c (by simp)
      nd.1.1 nd.1.2.1 nd.2.1.1)

theorem ruleBound {s A : Pts} (good : Legal s) (sub : A ⊆ s)
    {r : Rule} (ok : r.valid A = true) : (within s r.members).length ≤ r.cost := by
  simp only [Rule.valid,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ⟨h,k⟩|⟨h,k⟩
  · rw [h]; exact mutexBound good sub k
  · rw [h]; exact lineBound good k

abbrev Rules := List Rule
def fee : Rules → Point → Nat
  | [], _ => 0
  | r::rs, p => (if p ∈ r.members then r.weight else 0) + fee rs p

def budget : Rules → Nat
  | [] => 0
  | r::rs => r.weight * r.cost + budget rs

def tally (W : Rules) (s : Pts) : Nat := (s.map (fee W)).sum

theorem countFirst (r : Rule) (rs : Rules) (s : Pts) :
    tally (r::rs) s = r.weight * (within s r.members).length + tally rs s := by
  induction s with
  | nil => simp [within,tally]
  | cons p t ih =>
    unfold tally within at *
    by_cases h : p ∈ r.members
    · simp only [List.map_cons,List.sum_cons] at *
      rw [List.filter_cons_of_pos (by simpa using h),List.length_cons,Nat.mul_add,Nat.mul_one,ih]
      simp only [fee,ite_eq_left h]
      omega
    · simp only [List.map_cons,List.sum_cons] at *
      rw [List.filter_cons_of_neg (by simpa using h),ih]
      simp [fee,h,Nat.add_left_comm]

theorem tallyBound {s t A : Pts} (ok : Legal s) (sub : A ⊆ s)
    (nd : t.Nodup) (ts : t ⊆ s) {W : Rules}
    (rules : W.all (Rule.valid A)=true) : tally W t ≤ budget W := by
  induction W with
  | nil =>
    have zero : ∀ w, tally [] w=0 := by
      intro w
      induction w with
      | nil => rfl
      | cons p t ih => unfold tally at *; rw [List.map_cons,List.sum_cons,ih]; rfl
    rw [zero]; exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp rules
    have z : within t r.members ⊆ within s r.members := by
      intro p hp
      obtain ⟨ht,hr⟩ := memWithin.mp hp
      exact memWithin.mpr ⟨ts ht,hr⟩
    have h := Nat.le_trans ((ndWithin nd _).length_le_of_subset z) (ruleBound ok sub v)
    rw [countFirst,budget]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (ih w)

theorem tallyFloor {W : Rules} {s : Pts} {k : Nat}
    (l : ∀ p ∈ s, k ≤ fee W p) : k*s.length ≤ tally W s := by
  induction s with
  | nil => simp [tally]
  | cons p t ih =>
    have q := l p (by simp)
    have d := ih (fun x hx => l x (by simp [hx]))
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,tally,List.map_cons,List.sum_cons] at *
    omega

def covers (A E : Pts) (k : Nat) (rs : Rules) (p : Point) : Bool :=
  decide (p ∈ A ∨ p ∈ E) || decide (k ≤ fee rs p) ||
  A.any (fun a => A.any fun b => blocked a b p)

def Closed (n : Nat) (A E : Pts) : Prop :=
  ∀ s : Pts, Legal s → A ⊆ s → (∀ p ∈ E, p ∉ s) → s.length < n

theorem leaf {A E : Pts} {n k : Nat} {rs : Rules}
    (rules : rs.all (Rule.valid A)=true)
    (src : ∀ p : Point, covers A E k rs p = true)
    (bound : k*A.length+budget rs < k*n) : Closed n A E := by
  intro s ok inc exc
  let v := s.filter (fun p => decide (p ∉ A))
  have vs : v ⊆ s := fun _ h => (List.mem_filter.mp h).1
  have nd : v.Nodup := ok.1.filter _
  have sub : s ⊆ A++v := by
    intro p hp
    apply List.mem_append.mpr
    by_cases l : p ∈ A
    · exact Or.inl l
    · exact Or.inr (List.mem_filter.mpr ⟨hp, decide_eq_true l⟩)
  have h : ∀ p ∈ v, k ≤ fee rs p := by
    intro p hp
    have ps := vs hp
    have pa : p ∉ A := of_decide_eq_true (List.mem_filter.mp hp).2
    have pay := src p
    simp only [covers,Bool.or_eq_true,decide_eq_true_eq] at pay
    rcases pay with ((r|r)|r)|r
    · exact False.elim (pa r)
    · exact False.elim (exc p r ps)
    · exact r
    · obtain ⟨a,ha,y⟩ := List.any_eq_true.mp r
      obtain ⟨b,hb,z⟩ := List.any_eq_true.mp y
      exact False.elim (avoid ok (inc ha) (inc hb) ps z)
  have m := Nat.le_trans (tallyFloor h) (tallyBound ok inc nd vs rules)
  have j := Nat.mul_le_mul_left k (ok.1.length_le_of_subset sub)
  rw [List.length_append,Nat.mul_add] at j
  apply Nat.lt_of_not_ge
  intro he
  have e := Nat.mul_le_mul_left k he
  omega

theorem split {A E : Pts} {n : Nat} (p : Point)
    (left : Closed n (p::A) E) (right : Closed n A (p::E)) : Closed n A E := by
  intro s ok h e
  by_cases hp : p ∈ s
  · exact left s ok (List.cons_subset.mpr ⟨hp,h⟩) e
  · exact right s ok h (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|he
      · exact hp
      · exact e q he)

theorem finish (h : Closed 75 [] []) : answer75=false := by
  apply no.mpr
  intro s ok
  have l := h s ok (by simp) (by simp)
  omega

#print axioms leaf
#print axioms split
#print axioms finish
end Grid7.Direct.Cut
