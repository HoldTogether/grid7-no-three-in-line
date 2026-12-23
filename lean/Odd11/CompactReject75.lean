-- EN | Regression tests for invalid conflict leaves, insufficient bounds and truncated input.
import CompactRead75
namespace Grid7.Direct.ParityBlock.Compact
set_option Elab.async false
set_option maxHeartbeats 4500000

/-- No rules, then an unsupported claim of collinearity in a legal mask. -/
theorem rejectFakeConflict : chunk [7258780] "!!!!"=false := by native_decide

/-- No rules, then a zero-charge leaf. -/
theorem rejectFreeLeaf : chunk [7258780] "!!!#"=false := by native_decide
theorem rejectTruncation : chunk [7258780] ""=false := by native_decide
#print axioms rejectFakeConflict
#print axioms rejectFreeLeaf
#print axioms rejectTruncation
end Grid7.Direct.ParityBlock.Compact
