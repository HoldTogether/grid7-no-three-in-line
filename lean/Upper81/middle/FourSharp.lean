import FourLower
import FourCases
import ThirteenCompiled
namespace Grid7.FourSharp
open Thirteen

theorem maximum {x t : Nat} (p : Placement x t) :
    Reached x t ∧ (∀ s, Legal s → Heavy s x t → s.length ≤ peak x t) :=
  ⟨attained p,fun _ h f => upper (covers Compiled.catalog_run) Compiled.table_run checked h p f⟩

theorem cutoff {x t : Nat} {s : List Point} (hs : Legal s)
    (p : Placement x t) (high : Heavy s x t) : s.length ≤ 62 := by
  have bound := (maximum p).2 _ hs high
  unfold peak at bound
  split at bound <;> omega

#check maximum
#print axioms maximum
#check cutoff
#print axioms cutoff
end Grid7.FourSharp
