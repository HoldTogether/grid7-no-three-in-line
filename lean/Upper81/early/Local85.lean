import FlashExact
import Flash85
import PlainAll
import GapAll
import StrictRun
import ExtraAudit

namespace Grid7.Local
open Thirteen
set_option maxRecDepth 180000
set_option maxHeartbeats 0
set_option Elab.async false

theorem upper85 : Upper 85 :=
  Flash.upper85_of Ortho.obstruction (covers Compiled.catalog_run)
    Sprint.sides_le85 (n₁:=83) (n₂:=83) Flash.plainExact (by decide) Flash.gapExact (by decide)

theorem range_74_85 : Lower 74 ∧ Upper 85 := ⟨lower74,upper85⟩
#check range_74_85
#print axioms range_74_85
end Grid7.Local
