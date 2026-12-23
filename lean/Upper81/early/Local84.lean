import FlashExact
import Flash85
import PlainAll
import GapAll
import TunedGoals
import TAll
import StrictRun
import ExtraAudit

namespace Grid7.Local
open Thirteen
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false

theorem upper84 : Upper 84 :=
  Tuned.upper84_of Ortho.obstruction (covers Compiled.catalog_run)
    Sweep86.ranSides (n₁:=83) (n₂:=83) Flash.plainExact (by decide) Flash.gapExact (by decide)
    Tuned.ranNine

theorem range_74_84 : Lower 74 ∧ Upper 84 := ⟨lower74,upper84⟩
#check range_74_84
#print axioms range_74_84
end Grid7.Local
