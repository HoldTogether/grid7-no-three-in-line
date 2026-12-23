-- EN | Relate ordered coincidences to the sum of squared bin counts, including all diagonal
-- EN | pairs.
import WidthBoard75
namespace Grid7.Direct.Energy
open Grid7.Direct.Width
set_option maxHeartbeats 7200000
set_option maxRecDepth 60000
set_option Elab.async false

def mass {α : Type} (u : List α) (f : α → Nat) := (u.map f).sum

variable {α β : Type}

theorem plusMass {u : List α} (f g : α → Nat) :
    mass u (fun x=>f x+g x)=mass u f+mass u g := by
  induction u with
  | nil => rfl
  | cons a l ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    omega

theorem timesMass {u : List α} (k : Nat) (f : α → Nat) :
    mass u (fun x=>k*f x)=k*mass u f := by
  induction u with
  | nil => simp [mass]
  | cons a l ih =>
    simp only [mass,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

theorem fixedMass (u : List α) (k : Nat) : mass u (fun _=>k)=u.length*k := by
  induction u with
  | nil => simp [mass]
  | cons a l ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem massLe {f g : α → Nat} {u : List α}
    (h : ∀ i∈u,f i≤g i) : mass u f≤mass u g := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons p r ih => exact Nat.add_le_add (h p (.head _)) (ih (fun x hx=>h x (.tail _ hx)))

theorem massEq {f g : α → Nat} {u : List α}
    (h : ∀ i∈u,f i=g i) : mass u f=mass u g :=
  Nat.le_antisymm (massLe (fun i hi=>Nat.le_of_eq (h i hi))) (massLe (fun i hi=>Nat.le_of_eq (h i hi).symm))

theorem exchange (u : List α) (v : List β) (f : α → β → Nat) :
    mass u (fun a=>mass v (f a))=mass v (fun b=>mass u (fun a=>f a b)) := by
  induction u with
  | nil =>
    change 0=mass v (fun _=>0)
    rw [fixedMass,Nat.mul_zero]
  | cons a t ih =>
    change mass v (f a)+mass t (fun x=>mass v (f x))=
      mass v (fun y=>f a y+mass t (fun x=>f x y))
    rw [plusMass,ih]

def eqN (i j : Nat) := if i=j then 1 else 0

theorem selfRate (f : α → Nat) (u : List α) (i : Nat) :
    mass u (fun x=>eqN (f x) i)=(u.filter (fun p=>decide (f p=i))).length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq,eqN] at *
    by_cases e : f a = i <;> simp [e,ih] at * <;> omega

theorem uniqueRate {l : List α} (nd : l.Nodup) {x : α} (inL : x∈l) [DecidableEq α] :
    mass l (fun y=>if y=x then 1 else 0) = 1 := by
  induction l with
  | nil => contradiction
  | cons p t ih =>
    obtain ⟨h,d⟩:=List.nodup_cons.mp nd
    by_cases e : p=x
    · subst p
      have z : mass t (fun y=>if y=x then 1 else 0)=mass t (fun _=>0) :=
        massEq (fun y hy=>by rw [ite_eq_right (show y≠x from fun a=>h (a ▸ hy))])
      rw [fixedMass,Nat.mul_zero] at z
      simp [mass] at z ⊢
      exact z
    have k:=(List.mem_cons.mp inL).resolve_left (Ne.symm e)
    change (if p=x then 1 else 0) + mass t _=1
    rw [ite_eq_right e,Nat.zero_add,ih d k]

def coincidence (s : Sites) (f : Point → Nat) :=
  mass s (fun p=>mass s (fun q=>eqN (f q) (f p)))

def hits (s : Sites) (f : Point → Nat) (i : Nat) := (cells s f i).length

theorem expand {s : Sites} {f : Point → Nat} {r : Nat}
    (b : ∀ p∈s, f p<r) (g : Nat → Nat) :
    mass s (fun p=>g (f p)) = mass (List.range r) (fun i=>g i*hits s f i) := by
  have z (p : Point) (hp : p∈s) :
      g (f p)=mass (List.range r) (fun i=>g i*eqN (f p) i) := by
    have e:=uniqueRate (List.nodup_range (n:=r)) (List.mem_range.mpr (b p hp))
    calc
      _ = g (f p)*mass (List.range r) (fun i=>if i=f p then 1 else 0) := by rw [e,Nat.mul_one]
      _ = _ := by
        rw [←timesMass];apply massEq
        intro i _
        by_cases t : i=f p
        · subst i; simp [eqN]
        simp [eqN,t,Ne.symm t]
  rw [massEq z,exchange]
  apply massEq
  intro i _
  rw [timesMass,selfRate]
  rfl

theorem hist {s : Sites} {f : Point → Nat} {r : Nat}
    (b : ∀ p∈s, f p<r) : mass (List.range r) (hits s f)=s.length := by
  have a:=expand b (fun _=>1)
  rw [fixedMass,Nat.mul_one] at a
  simpa only [Nat.one_mul] using a.symm

-- EN | Each bin of size h contributes h times h ordered pairs.
theorem squares {s : Sites} {f : Point → Nat} {r : Nat}
    (b : ∀ p∈s, f p<r) :
    coincidence s f=mass (List.range r) (fun i=>hits s f i * hits s f i) := by
  unfold coincidence
  rw [←expand b (hits s f)]
  apply massEq
  intro p _
  exact selfRate f s _

theorem parity {f : α → Nat} (l : List α) :
    mass l (fun x=>f x*f x)%2=mass l f%2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (f p*f p+mass l _)%2=(f p+mass l f)%2
    rw [Nat.add_mod,Nat.add_mod (f p),ih,Nat.mul_mod]
    have z : f p%2=0 ∨ f p%2=1:=by omega
    rcases z with a|a <;> simp [a]

theorem odd {s : Sites} {f : Point → Nat} {r : Nat}
    (n : s.length=75) (b : ∀ p∈s, f p<r) : coincidence s f%2=1 := by
  rw [squares b,parity,hist b,n]

-- EN | Two fixed coordinates specify a line. Its occupancy is at most two, and the odd total
-- EN | sharpens the resulting estimate.
theorem column {s : Sites} {f : Point → Nat}
    (n : s.length=75) (b : ∀ p∈s, f p<49) (v : thin s f) :
    coincidence s f≤149 := by
  have h:=odd n b
  have e : coincidence s f ≤ mass s (fun _=>2) := by
    apply massLe
    intro p _
    rw [selfRate]
    exact v _
  rw [fixedMass] at e
  omega

-- EN | The most balanced seven bins have sizes 10, 10, 11, 11, 11, 11, 11.
theorem profile {s : Sites} {f : Point → Nat} (n : s.length=75)
    (b : ∀ p∈s, f p<7) : 805≤coincidence s f := by
  have h (x : Nat) : 21*x ≤ x*x + 110 := by
    have v : 0≤((x:Int)-10)*((x:Int)-11) := by
      by_cases e : x≤10
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact Int.mul_nonneg (by omega) (by omega)
    have a : (21:Int)*x ≤ x*x + 110 := by grind
    exact_mod_cast a
  have e:=massLe (u:=List.range 7) (f:=fun i=>21*hits s f i)
    (g:=fun i=>hits s f i*hits s f i+110) (fun i _=>h _)
  rw [timesMass,hist b,n,plusMass,←squares b,fixedMass,List.length_range] at e
  omega

#print axioms column
#print axioms profile
end Grid7.Direct.Energy
