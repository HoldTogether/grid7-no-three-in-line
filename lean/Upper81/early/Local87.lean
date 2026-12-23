import Profiles86
import SidesAll
import ThirteenCompiled
import ExtraAudit

namespace Grid7.Local
open Sweep86
theorem upper87 : Upper 87 :=
  lower_to87 Ortho.obstruction (Thirteen.covers Thirteen.Compiled.catalog_run) ranSides

theorem range_74_87 : Lower 74 ∧ Upper 87 := ⟨lower74, upper87⟩
#check range_74_87
#print axioms range_74_87
end Grid7.Local
