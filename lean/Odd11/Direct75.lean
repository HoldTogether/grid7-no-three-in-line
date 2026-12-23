-- EN | Grid points, legality and the finite decision problem for 75 points. See yes and no for
-- EN | the exact meaning of the Boolean answer.
/- Direct question in {0, …, 6}^3. Uses only Lean's standard library.
   Lower 75 means that 75 distinct points exist with no three collinear.
   Upper 74 rules out every such set. The proof of yes/no checks the
   specification of answer75. This file makes no claim that answer75 has
   been evaluated. The examples near the end do run under the kernel. -/
import Std

namespace Grid7

structure Point where
  x : Fin 7
  y : Fin 7
  z : Fin 7
  deriving DecidableEq, Repr

-- EN | The three integer minors vanish exactly for collinearity over the reals. No equal-
-- EN | spacing test is used. Distinctness is separate from the geometric condition on triples.
def Collinear (a b c : Point) : Prop :=
  let x := (b.x.val : Int) - a.x.val
  let y := (b.y.val : Int) - a.y.val
  let z := (b.z.val : Int) - a.z.val
  let u := (c.x.val : Int) - a.x.val
  let v := (c.y.val : Int) - a.y.val
  let w := (c.z.val : Int) - a.z.val
  x * v = y * u ∧ x * w = z * u ∧ y * w = z * v

instance (a b c : Point) : Decidable (Collinear a b c) := by
  unfold Collinear
  infer_instance

def Free (s : List Point) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear a b c

def Legal (s : List Point) : Prop := s.Nodup ∧ Free s

def Upper (n : Nat) : Prop := ∀ s : List Point, Legal s → s.length ≤ n

def Lower (n : Nat) : Prop := ∃ s : List Point, Legal s ∧ s.length = n


end Grid7


namespace Grid7

theorem Legal.of_subset {s t : List Point} (hs : Legal s)
    (ht : t.Nodup) (sub : ∀ p ∈ t, p ∈ s) : Legal t := by
  refine ⟨ht, ?_⟩
  intro a ha b hb c hc
  exact hs.2 a (sub a ha) b (sub b hb) c (sub c hc)

theorem Legal.cut {s : List Point} (hs : Legal s) (k : Nat) : Legal (s.take k) := by
  exact hs.of_subset (hs.1.take) (fun _ h => (List.take_sublist k s).subset h)

theorem Legal.filter {s : List Point} (hs : Legal s) (f : Point → Bool) :
    Legal (s.filter f) := by
  exact hs.of_subset (hs.1.filter _) (fun _ h => (List.mem_filter.mp h).1)

theorem upper_iff {n : Nat} : Upper n ↔ ¬ Lower (n + 1) := by
  constructor
  · rintro hu ⟨s, hs, hn⟩
    have h := hu s hs
    omega
  · intro h s hs
    apply Nat.le_of_not_gt
    intro hl
    exact h ⟨s.take (n + 1), hs.cut (n + 1), by
        rw [List.length_take, Nat.min_eq_left hl]⟩

namespace Direct
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option Elab.async false
abbrev Sites := List Point

theorem swapFirst {a b c : Point} (h : Collinear a b c) : Collinear b a c := by
  unfold Collinear at *
  grind
theorem swapLast {a b c : Point} (h : Collinear a b c) : Collinear a c b := by
  unfold Collinear at *
  grind

-- For each anchor, check each unordered pair of later points exactly once.
def pairs (x : Point) : Sites → Bool
  | [] => true
  | p::r => r.all (fun q => !decide (Collinear x p q)) && pairs x r

def safe (x : Point) (s : Sites) : Bool :=
  !(s.contains x) && pairs x s

def valid : Sites → Bool
  | [] => true
  | x::s => safe x s && valid s

def verify (n : Nat) (s : Sites) : Bool := (s.length == n) && valid s
def check75 (s : Sites) := verify 75 s

variable {s a r t : Sites} {p : Point} {k : Nat}

theorem pairs_iff (x : Point) (nd : s.Nodup) :
    pairs x s = true ↔
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ Collinear x p q := by
  induction s with
  | nil => simp [pairs]
  | cons p r ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [pairs,Bool.and_eq_true,List.all_eq_true,ih tail]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    constructor
    · rintro ⟨l,r0⟩ b hb c hc bc h
      rcases List.mem_cons.mp hb with rfl | h1 <;> rcases List.mem_cons.mp hc with rfl | h2
      · exact bc rfl
      · exact l _ h2 h
      · exact l _ h1 (swapLast h)
      · exact r0 _ h1 _ h2 bc h
    · intro h
      exact ⟨fun q hq => h p (by simp) q (.tail _ hq) (by rintro rfl; contradiction),
        fun b hb c hc => h b (.tail _ hb) c (.tail _ hc)⟩

theorem safe_iff (ha : Legal a) : safe p a = true ↔ Legal (p::a) := by
  rw [safe,Bool.and_eq_true,pairs_iff p ha.1]
  have nm : (!a.contains p)=true ↔ p ∉ a := by simp
  rw [nm]
  constructor
  · rintro ⟨no,u⟩
    refine ⟨List.nodup_cons.mpr ⟨no,ha.1⟩,?_⟩
    intro x hx y hy z hz xy xz yz col
    rcases List.mem_cons.mp hx with rfl | ax
    · exact u y ((List.mem_cons.mp hy).resolve_left xy.symm)
        z ((List.mem_cons.mp hz).resolve_left xz.symm) yz col
    rcases List.mem_cons.mp hy with rfl | ay
    · exact u x ax z ((List.mem_cons.mp hz).resolve_left yz.symm) xz (swapFirst col)
    rcases List.mem_cons.mp hz with rfl | az
    · exact u x ax y ay xy (swapFirst (swapLast col))
    exact ha.2 x ax y ay z az xy xz yz col
  · intro h
    have e := (List.nodup_cons.mp h.1).1
    refine ⟨e,?_⟩
    intro x hx y hy xy
    exact h.2 p (by simp) x (.tail _ hx) y (.tail _ hy)
      (by rintro rfl;contradiction) (by rintro rfl;contradiction) xy

theorem right_legal (h : Legal (t++a)) : Legal a :=
  h.of_subset ((List.sublist_append_right t a).nodup h.1) (fun _ hp => List.mem_append_right _ hp)

theorem reorder (h : Legal s) (e : s.Perm t) : Legal t :=
  h.of_subset (e.nodup_iff.mp h.1) (fun _ hp => e.symm.subset hp)

theorem valid_iff : valid s = true ↔ Legal s := by
  induction s with
  | nil => simp [valid,Legal,Free]
  | cons p a ih =>
    rw [valid,Bool.and_eq_true,ih]
    constructor
    · exact fun ⟨b,h⟩ => (safe_iff h).mp b
    intro h
    have ha := right_legal (t:=[p]) h
    exact ⟨(safe_iff ha).mpr h,ha⟩

theorem verify_iff (n : Nat) (s : Sites) : verify n s = true ↔ Legal s ∧ s.length=n := by
  rw [verify,Bool.and_eq_true,beq_iff_eq,valid_iff,and_comm]

theorem witness75 (s : Sites) (h : check75 s = true) : Lower 75 :=
  ⟨s,(verify_iff 75 s).mp h⟩

theorem check_exact : (∃ s, check75 s=true) ↔ Lower 75 := by
  simp only [check75,verify_iff,Lower]

#print axioms verify_iff
#print axioms check_exact
#print axioms witness75
end Direct
end Grid7

namespace Grid7.Direct
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option Elab.async false

def box : Sites :=
  (List.finRange 7).flatMap fun x =>
    (List.finRange 7).flatMap fun y =>
      (List.finRange 7).map fun z => ⟨x,y,z⟩

theorem in_box (p : Point) : p ∈ box :=
  List.mem_flatMap.mpr ⟨p.x,List.mem_finRange _,
    List.mem_flatMap.mpr ⟨p.y,List.mem_finRange _,
      List.mem_map.mpr ⟨p.z,List.mem_finRange _,rfl⟩⟩⟩

/-- Pick exactly k additional distinct points from pool, keeping all of chosen. -/
def Reach (k : Nat) (chosen pool : Sites) : Prop :=
  ∃ more : Sites, more.length=k ∧ more ⊆ pool ∧ Legal (more++chosen)

def trim (chosen pool : Sites) : Sites := pool.filter (fun x => safe x chosen)

variable {a b r t : Sites} {k : Nat} {x : Point}
theorem root (k : Nat) : Reach k [] box ↔ Lower k := by
  constructor
  · rintro ⟨s,h,_,e⟩
    exact ⟨s,by simpa only [List.append_nil] using e,h⟩
  rintro ⟨s,h,e⟩
  exact ⟨s,e,fun ⦃p⦄ _ => in_box p,by simpa only [List.append_nil] using h⟩

theorem zero : Reach 0 a r ↔ Legal a := by
  constructor
  · rintro ⟨t,_,_,h⟩
    exact right_legal h
  exact fun h => ⟨[],rfl,by simp,h⟩

theorem move (leg : Legal (t++a)) (h : x ∈ t) :
    Legal (t.erase x ++ x :: a) := by
  have m := (List.perm_cons_erase h).append_right a
  exact reorder leg (m.trans List.perm_middle.symm)

theorem possible (leg : Legal (t++a)) (h : x ∈ t) : safe x a=true :=
  (safe_iff (right_legal leg)).mpr (right_legal (move leg h))

theorem capacity (w : Reach k a r) : k ≤ r.length := by
  obtain ⟨t,rfl,e,leg⟩ := w
  exact ((List.sublist_append_left t a).nodup leg.1).length_le_of_subset e

theorem pruning : Reach k a (trim a r) ↔ Reach k a r := by
  constructor
  · rintro ⟨t,e,u,h⟩
    exact ⟨t,e,fun ⦃p⦄ hp => (List.mem_filter.mp (u hp)).1,h⟩
  rintro ⟨t,e,u,h⟩
  exact ⟨t,e,fun ⦃p⦄ hp => List.mem_filter.mpr ⟨u hp,possible h hp⟩,h⟩

theorem alternative :
    Reach (k+1) a (x::r) ↔
     (safe x a=true ∧ Reach k (x::a) (trim (x::a) r)) ∨ Reach (k+1) a r := by
  rw [pruning]
  constructor
  · rintro ⟨t,l,h,u⟩
    by_cases w : x ∈ t
    · have left := move u w
      have nod := (List.sublist_append_left t a).nodup u.1
      have miss := (List.nodup_cons.mp ((List.perm_cons_erase w).nodup_iff.mp nod)).1
      refine .inl ⟨possible u w,t.erase x,?_,?_,left⟩
      · rw [List.length_erase_of_mem w,l]
        omega
      intro p hp
      have ne : p≠x := by rintro rfl;contradiction
      exact (List.mem_cons.mp (h (List.mem_of_mem_erase hp))).resolve_left ne
    · refine .inr ⟨t,l,?_,u⟩
      intro p hp
      have ne : p≠x := by rintro rfl;contradiction
      exact (List.mem_cons.mp (h hp)).resolve_left ne
  rintro (⟨_,t,l,h,u⟩ | ⟨t,l,h,u⟩)
  · refine ⟨x::t,by simp [l],?_,reorder u List.perm_middle⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact .head _
    · exact .tail _ (h hp)
  · exact ⟨t,l,fun ⦃p⦄ hp => .tail _ (h hp),u⟩

theorem trim_short (x : Point) (a r : Sites) :
    (trim (x::a) r).length < (x::r).length :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

def search (k : Nat) (a r : Sites) : Bool :=
  match k, r with
  | 0, _ => valid a
  | _+1, [] => false
  | m+1, p::u =>
    if (p::u).length < m+1 then false
    else (safe p a && search m (p::a) (trim (p::a) u)) || search (m+1) a u
termination_by r.length
decreasing_by
  · exact trim_short _ _ _
  · simp

theorem search_exact (k : Nat) (a r : Sites) : search k a r = true ↔ Reach k a r := by
  cases k with
  | zero => rw [search,valid_iff,zero]
  | succ m =>
    cases r with
    | nil =>
      rw [search]
      exact ⟨by intro h;contradiction,fun v => False.elim (by have := capacity v; simp at this)⟩
    | cons p u =>
      rw [search]
      split
      · rename_i h
        exact ⟨by intro z;contradiction,fun v => False.elim (Nat.not_le_of_gt h (capacity v))⟩
      · have sm := trim_short p a u
        have sn : u.length < (p::u).length := by simp
        rw [Bool.or_eq_true,Bool.and_eq_true,search_exact m (p::a) (trim (p::a) u),
            search_exact (m+1) a u,alternative]
termination_by r.length

/-- Keep the logical decision transparent, without evaluating it at library load. -/
-- EN | The term specifies a finite search. The results in this package do not require
-- EN | evaluating it.
noncomputable def answer75 : Bool := search 75 [] box

/-- Explicit evaluation only. There is no automatic invocation. -/
def runDecision (size : Nat) : Bool := search size [] box
theorem explicit75 : runDecision 75=answer75 := rfl

-- EN | This direction lets a proof start with a concrete witness instead of executing the
-- EN | search.
theorem yes : answer75=true ↔ Lower 75 :=
  (search_exact 75 [] box).trans (root 75)

theorem no : answer75=false ↔ Upper 74 := by
  rw [Bool.eq_false_iff,upper_iff]
  exact not_congr yes

noncomputable def decide75 : Decidable (Lower 75) := by
  cases eq : answer75 with
  | true => exact isTrue (yes.mp eq)
  | false => exact isFalse (fun h => Bool.false_ne_true (eq.symm.trans (yes.mpr h)))

#print axioms root
#print axioms search_exact
#print axioms yes
#print axioms no
#print axioms decide75
end Grid7.Direct

namespace Grid7.Direct
set_option maxHeartbeats 18000000
set_option maxRecDepth 95000
set_option Elab.async false

-- The known 74-site construction from Nishida, printed as integer triples.
def example74 : Sites := [
  ⟨0,0,5⟩, ⟨0,1,2⟩, ⟨0,2,1⟩, ⟨0,3,3⟩, ⟨0,3,4⟩, ⟨0,4,3⟩, ⟨0,4,6⟩, ⟨0,5,0⟩, ⟨0,6,4⟩,
  ⟨1,0,0⟩, ⟨1,0,2⟩, ⟨1,1,4⟩, ⟨1,1,6⟩, ⟨1,2,0⟩, ⟨1,3,5⟩, ⟨1,3,6⟩, ⟨1,4,1⟩, ⟨1,5,3⟩, ⟨1,5,5⟩, ⟨1,6,1⟩, ⟨1,6,3⟩,
  ⟨2,0,2⟩, ⟨2,0,3⟩, ⟨2,1,4⟩, ⟨2,1,5⟩, ⟨2,2,0⟩, ⟨2,3,0⟩, ⟨2,4,1⟩, ⟨2,5,1⟩, ⟨2,5,5⟩, ⟨2,6,6⟩,
  ⟨3,0,1⟩, ⟨3,0,5⟩, ⟨3,1,0⟩, ⟨3,1,1⟩, ⟨3,2,4⟩, ⟨3,2,5⟩, ⟨3,3,6⟩, ⟨3,4,2⟩, ⟨3,4,6⟩, ⟨3,5,0⟩, ⟨3,5,2⟩, ⟨3,6,3⟩, ⟨3,6,4⟩,
  ⟨4,0,4⟩, ⟨4,1,2⟩, ⟨4,1,5⟩, ⟨4,2,1⟩, ⟨4,4,0⟩, ⟨4,4,4⟩, ⟨4,5,1⟩, ⟨4,5,6⟩, ⟨4,6,5⟩, ⟨4,6,6⟩,
  ⟨5,0,1⟩, ⟨5,0,4⟩, ⟨5,1,0⟩, ⟨5,1,6⟩, ⟨5,3,5⟩, ⟨5,4,0⟩, ⟨5,5,3⟩, ⟨5,6,1⟩,
  ⟨6,0,0⟩, ⟨6,0,3⟩, ⟨6,1,3⟩, ⟨6,2,4⟩, ⟨6,2,5⟩, ⟨6,3,0⟩, ⟨6,3,1⟩, ⟨6,4,2⟩, ⟨6,4,4⟩, ⟨6,5,2⟩, ⟨6,5,6⟩, ⟨6,6,5⟩]

private theorem prepend {p : Point} {s : Sites} (front : safe p s = true)
    (tail : valid s = true) : valid (p::s) = true := by
  rw [valid,front,tail]
  rfl

private theorem t74 : valid (example74.drop 74)=true := by decide +kernel
private theorem t73 : valid (example74.drop 73)=true := prepend (by decide +kernel) t74
private theorem t72 : valid (example74.drop 72)=true := prepend (by decide +kernel) t73
private theorem t71 : valid (example74.drop 71)=true := prepend (by decide +kernel) t72
private theorem t70 : valid (example74.drop 70)=true := prepend (by decide +kernel) t71
private theorem t69 : valid (example74.drop 69)=true := prepend (by decide +kernel) t70
private theorem t68 : valid (example74.drop 68)=true := prepend (by decide +kernel) t69
private theorem t67 : valid (example74.drop 67)=true := prepend (by decide +kernel) t68
private theorem t66 : valid (example74.drop 66)=true := prepend (by decide +kernel) t67
private theorem t65 : valid (example74.drop 65)=true := prepend (by decide +kernel) t66
private theorem t64 : valid (example74.drop 64)=true := prepend (by decide +kernel) t65
private theorem t63 : valid (example74.drop 63)=true := prepend (by decide +kernel) t64
private theorem t62 : valid (example74.drop 62)=true := prepend (by decide +kernel) t63
private theorem t61 : valid (example74.drop 61)=true := prepend (by decide +kernel) t62
private theorem t60 : valid (example74.drop 60)=true := prepend (by decide +kernel) t61
private theorem t59 : valid (example74.drop 59)=true := prepend (by decide +kernel) t60
private theorem t58 : valid (example74.drop 58)=true := prepend (by decide +kernel) t59
private theorem t57 : valid (example74.drop 57)=true := prepend (by decide +kernel) t58
private theorem t56 : valid (example74.drop 56)=true := prepend (by decide +kernel) t57
private theorem t55 : valid (example74.drop 55)=true := prepend (by decide +kernel) t56
private theorem t54 : valid (example74.drop 54)=true := prepend (by decide +kernel) t55
private theorem t53 : valid (example74.drop 53)=true := prepend (by decide +kernel) t54
private theorem t52 : valid (example74.drop 52)=true := prepend (by decide +kernel) t53
private theorem t51 : valid (example74.drop 51)=true := prepend (by decide +kernel) t52
private theorem t50 : valid (example74.drop 50)=true := prepend (by decide +kernel) t51
private theorem t49 : valid (example74.drop 49)=true := prepend (by decide +kernel) t50
private theorem t48 : valid (example74.drop 48)=true := prepend (by decide +kernel) t49
private theorem t47 : valid (example74.drop 47)=true := prepend (by decide +kernel) t48
private theorem t46 : valid (example74.drop 46)=true := prepend (by decide +kernel) t47
private theorem t45 : valid (example74.drop 45)=true := prepend (by decide +kernel) t46
private theorem t44 : valid (example74.drop 44)=true := prepend (by decide +kernel) t45
private theorem t43 : valid (example74.drop 43)=true := prepend (by decide +kernel) t44
private theorem t42 : valid (example74.drop 42)=true := prepend (by decide +kernel) t43
private theorem t41 : valid (example74.drop 41)=true := prepend (by decide +kernel) t42
private theorem t40 : valid (example74.drop 40)=true := prepend (by decide +kernel) t41
private theorem t39 : valid (example74.drop 39)=true := prepend (by decide +kernel) t40
private theorem t38 : valid (example74.drop 38)=true := prepend (by decide +kernel) t39
private theorem t37 : valid (example74.drop 37)=true := prepend (by decide +kernel) t38
private theorem t36 : valid (example74.drop 36)=true := prepend (by decide +kernel) t37
private theorem t35 : valid (example74.drop 35)=true := prepend (by decide +kernel) t36
private theorem t34 : valid (example74.drop 34)=true := prepend (by decide +kernel) t35
private theorem t33 : valid (example74.drop 33)=true := prepend (by decide +kernel) t34
private theorem t32 : valid (example74.drop 32)=true := prepend (by decide +kernel) t33
private theorem t31 : valid (example74.drop 31)=true := prepend (by decide +kernel) t32
private theorem t30 : valid (example74.drop 30)=true := prepend (by decide +kernel) t31
private theorem t29 : valid (example74.drop 29)=true := prepend (by decide +kernel) t30
private theorem t28 : valid (example74.drop 28)=true := prepend (by decide +kernel) t29
private theorem t27 : valid (example74.drop 27)=true := prepend (by decide +kernel) t28
private theorem t26 : valid (example74.drop 26)=true := prepend (by decide +kernel) t27
private theorem t25 : valid (example74.drop 25)=true := prepend (by decide +kernel) t26
private theorem t24 : valid (example74.drop 24)=true := prepend (by decide +kernel) t25
private theorem t23 : valid (example74.drop 23)=true := prepend (by decide +kernel) t24
private theorem t22 : valid (example74.drop 22)=true := prepend (by decide +kernel) t23
private theorem t21 : valid (example74.drop 21)=true := prepend (by decide +kernel) t22
private theorem t20 : valid (example74.drop 20)=true := prepend (by decide +kernel) t21
private theorem t19 : valid (example74.drop 19)=true := prepend (by decide +kernel) t20
private theorem t18 : valid (example74.drop 18)=true := prepend (by decide +kernel) t19
private theorem t17 : valid (example74.drop 17)=true := prepend (by decide +kernel) t18
private theorem t16 : valid (example74.drop 16)=true := prepend (by decide +kernel) t17
private theorem t15 : valid (example74.drop 15)=true := prepend (by decide +kernel) t16
private theorem t14 : valid (example74.drop 14)=true := prepend (by decide +kernel) t15
private theorem t13 : valid (example74.drop 13)=true := prepend (by decide +kernel) t14
private theorem t12 : valid (example74.drop 12)=true := prepend (by decide +kernel) t13
private theorem t11 : valid (example74.drop 11)=true := prepend (by decide +kernel) t12
private theorem t10 : valid (example74.drop 10)=true := prepend (by decide +kernel) t11
private theorem t9 : valid (example74.drop 9)=true := prepend (by decide +kernel) t10
private theorem t8 : valid (example74.drop 8)=true := prepend (by decide +kernel) t9
private theorem t7 : valid (example74.drop 7)=true := prepend (by decide +kernel) t8
private theorem t6 : valid (example74.drop 6)=true := prepend (by decide +kernel) t7
private theorem t5 : valid (example74.drop 5)=true := prepend (by decide +kernel) t6
private theorem t4 : valid (example74.drop 4)=true := prepend (by decide +kernel) t5
private theorem t3 : valid (example74.drop 3)=true := prepend (by decide +kernel) t4
private theorem t2 : valid (example74.drop 2)=true := prepend (by decide +kernel) t3
private theorem t1 : valid (example74.drop 1)=true := prepend (by decide +kernel) t2
private theorem t0 : valid (example74.drop 0)=true := prepend (by decide +kernel) t1

theorem lower74 : Lower 74 := ⟨example74,valid_iff.mp t0,by decide +kernel⟩

theorem too_short : check75 example74=false := by decide +kernel
theorem repeated : check75 (⟨0,1,2⟩::example74)=false := by decide +kernel
theorem failed_extension : check75 (⟨0,0,0⟩::example74)=false := by decide +kernel
theorem unequal_spacing : verify 3 [⟨0,0,0⟩,⟨1,2,1⟩,⟨3,6,3⟩]=false := by decide +kernel
theorem triangle : verify 3 [⟨0,0,0⟩,⟨1,2,1⟩,⟨3,6,4⟩]=true := by decide +kernel

#print axioms lower74
#print axioms failed_extension
end Grid7.Direct

namespace Grid7.Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- A concrete, unconditional equivalence for the exact value. -/
theorem exact_if_false : answer75=false ↔ (Lower 74 ∧ Upper 74) :=
  ⟨fun h => ⟨lower74,no.mp h⟩,fun h => no.mpr h.2⟩

/-- In particular even an unsorted solution containing no full plane is covered. -/
theorem all_cases (s : Sites) (h : Legal s) (n : s.length ≥ 75) : answer75=true := by
  apply yes.mpr
  exact ⟨s.take 75,h.cut 75,by rw [List.length_take,Nat.min_eq_left n]⟩

theorem negative_route (h : ¬ Lower 75) : Lower 74 ∧ Upper 74 :=
  exact_if_false.mp (Bool.eq_false_iff.mpr (fun q => h (yes.mp q)))

-- All three coordinates move on the long line below and the spacings differ.
def line : Sites := [⟨0,0,0⟩,⟨1,2,1⟩,⟨3,6,3⟩]
def four : Sites := line ++ [⟨3,6,4⟩]
theorem test_no : ¬ Reach 3 [] line :=
  fun h => Bool.false_ne_true ((show search 3 [] line=false by decide +kernel).symm.trans
    ((search_exact _ _ _).mpr h))
theorem test_yes : Reach 3 [] four :=
  (search_exact _ _ _).mp (by decide +kernel)
theorem test_over : ¬ Reach 4 [] four :=
  fun h => Bool.false_ne_true ((show search 4 [] four=false by decide +kernel).symm.trans
    ((search_exact _ _ _).mpr h))

#print axioms exact_if_false
#print axioms all_cases
#print axioms negative_route
#print axioms test_no
#print axioms test_yes
#print axioms test_over
end Grid7.Direct