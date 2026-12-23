import Profiles86
import SidesAll
import MidAll
import WideAll
import WidePlace
import ThirteenCompiled
import DeepCompiled
import ExtraAudit

namespace Grid7.Local
open Sweep86
theorem upper86 : Upper 86 :=
  lower_to86 Ortho.obstruction (Thirteen.covers Thirteen.Compiled.catalog_run)
    ranSides ranMid Sieve.Compiled.deep_run
    (Wide86.limit (Thirteen.covers Thirteen.Compiled.catalog_run) Wide86.ranWide)

theorem range_74_86 : Lower 74 ∧ Upper 86 := ⟨lower74, upper86⟩
#check range_74_86
#print axioms range_74_86
end Grid7.Local
