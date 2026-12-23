import Joint
import Focus28RowCoverage
import Focus28ColumnCoverage
import Focus28Witness
import Full157RowCoverage
import Full157ColumnCoverage
import Full157Witness

namespace Grid7.Joint
open Template Window83 Replay Census

set_option maxHeartbeats 2000000
set_option maxRecDepth 160000
set_option Elab.async false

abbrev Covered := byRow RowWindows.log Focus28.jobs Focus28.prefixes ∨
  byColumn ColumnWindows.log Focus28.jobs Focus28.prefixes ∨
  byRow RowWindows.log Full157.jobs Full157.prefixes ∨
  byColumn ColumnWindows.log Full157.jobs Full157.prefixes

theorem one_run_suffices (h : Covered) : Upper 83 := by
  rcases h with a|b|c|d
  · exact Focus28.ifRow a
  · exact Focus28.ifColumn b
  · exact Full157.ifRow c
  · exact Full157.ifColumn d

theorem missing28 (big : Lower 84) :
    SameGap Focus28.jobs Focus28.prefixes Focus28.records :=
  gap Focus28.loc key_schedules Focus28.ran (Focus28.absent big)

theorem missing157 (big : Lower 84) :
    SameGap Full157.jobs Full157.prefixes Full157.records :=
  gap Full157.loc all_schedules Full157.ran (Full157.absent big)

theorem mixed_suffices (h : Suffices Focus28.jobs Focus28.prefixes Focus28.records ∨
    Suffices Full157.jobs Full157.prefixes Full157.records) : Upper 83 := by
  apply upper_iff.mpr
  intro big
  rcases h with h|h
  · exact exclude h (missing28 big)
  · exact exclude h (missing157 big)

theorem both_missing (big : Lower 84) :
    Located RowWindows.log ColumnWindows.log Focus28.jobs Focus28.prefixes Focus28.records ∧
    Located RowWindows.log ColumnWindows.log Full157.jobs Full157.prefixes Full157.records ∧
    BoardCount.HasReal Focus28.jobs 1333 ∧ BoardCount.HasReal Full157.jobs 5409 ∧
    ¬Covered :=
  ⟨locate sizes_run RowWindows.checkedCore ColumnWindows.checkedCore (missing28 big),
   locate sizes_run RowWindows.checkedFull ColumnWindows.checkedFull (missing157 big),
   Focus28.forced_extra big,Full157.forced_extra big,
   fun h => upper_iff.mp (one_run_suffices h) big⟩

#check one_run_suffices
#check mixed_suffices
#check both_missing
#print axioms one_run_suffices
#print axioms mixed_suffices
#print axioms both_missing
end Grid7.Joint
