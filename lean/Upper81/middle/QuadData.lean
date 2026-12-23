import QuadFilter
namespace Grid7.Thirteen
open Plane Template
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option Elab.async false

def position (a b scale : Nat) :=
  if b ≤ a ∧ (a-b)%scale = 0 ∧ (a-b)/scale < 7 then (a-b)/scale else 7

def projection (f : Nat → Nat → Nat) (u v : Nat) :=
  let y := f (u/7) (v/7)
  let z := f (u%7) (v%7)
  if y < 7 ∧ z < 7 then y*7+z else 49

def leftRay := projection (fun a b => position (2*a) b 1)
def rightRay := projection (fun a b => position (2*b) a 1)
def longRay := projection (fun a b => position (3*b) (2*a) 1)
def shortRay := projection (fun a b => position (3*b) a 2)

def rayCheck (f : Nat → Nat → Nat) (i j k : Nat) :=
  (List.range 49).all fun u => (List.range 49).all fun v =>
    decide (49 ≤ f u v) || decide (across i j k u v (f u v))

theorem ray_ok (f : Nat → Nat → Nat) (i j k : Nat)
    (h : rayCheck f i j k = true) : accurate (product f) i j k := by
  intro u v hu hv lt
  rw [square_product f hu hv] at lt ⊢
  have e := List.all_eq_true.mp (List.all_eq_true.mp h u (List.mem_range.mpr hu))
    v (List.mem_range.mpr hv)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  exact e.resolve_left (Nat.not_le.mpr lt)

def rays : Tables := ⟨product leftRay,product rightRay,product longRay,product shortRay⟩

theorem left_ok : rayCheck leftRay 1 2 0 = true := by decide +kernel
theorem right_ok : rayCheck rightRay 1 2 3 = true := by decide +kernel
theorem long_ok : rayCheck longRay 0 1 3 = true := by decide +kernel
theorem short_ok : rayCheck shortRay 0 2 3 = true := by decide +kernel

theorem rays_sound : Sound rays :=
  ⟨ray_ok _ _ _ _ left_ok,ray_ok _ _ _ _ right_ok,
   ray_ok _ _ _ _ long_ok,ray_ok _ _ _ _ short_ok⟩

abbrev Shape := Nat × Nat × Nat × Nat
def choices : List Shape := [
  (176274055365268,45355861305364,90710179107850,88154210567464),
  (20342508672010,45355861305364,176291234972308,70562025571624)]
def listed (a b c d : Nat) := choices.contains (a,b,c,d)

end Grid7.Thirteen
