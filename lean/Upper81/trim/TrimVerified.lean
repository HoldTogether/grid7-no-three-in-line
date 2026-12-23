import TrimAssignments
namespace Grid7.Trim
set_option maxHeartbeats 0
set_option maxRecDepth 260000
set_option Elab.async false

theorem widths : shapes.length = 1519 ∧ codes.length = 1519 := by native_decide
#print axioms widths

theorem aligned : paired.all verifies = true := by native_decide
#print axioms aligned

theorem upper82 (ok : Negative) : Upper 82 :=
  conditional (widths.1.trans widths.2.symm) aligned ok

#check upper82
#print axioms upper82
end Grid7.Trim
