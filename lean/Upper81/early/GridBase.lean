import Std

namespace Grid7

structure Point where
  x : Fin 7
  y : Fin 7
  z : Fin 7
  deriving DecidableEq, Repr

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

def Target : Prop := Upper 83

end Grid7
