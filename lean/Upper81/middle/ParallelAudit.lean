import ParallelProof
import BothRuns
import MoreRowWindows
import MoreColumnWindows

namespace Grid7.Parallel
open Template Bridge Replay BoardCount Census Windows
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

abbrev Run21 := Selected.Local plan RowWindows.log ColumnWindows.log Duo82.previous Full157.prefixes
abbrev Run37 := Selected.Local New42.route MoreRowWindows.log MoreColumnWindows.log Duo82.fresh More42.prefixes
abbrev Run28 := Selected.Local New42.route MoreRowWindows.log MoreColumnWindows.log Alternate.fresh More42.prefixes

theorem standalone (check : Run28) : Upper 83 := independent83
  (Selected.enough sizes_run
    (Selected.restrict New42.standalone MoreRowWindows.checkedMore)
    (Selected.restrict New42.standalone MoreColumnWindows.checkedMore) check)

theorem together (a : Run21) (b : Run37) : Upper 82 :=
  paired82 (Selected.enough sizes_run
    (Selected.restrict Duo82.previous_jobs RowWindows.checkedFull)
    (Selected.restrict Duo82.previous_jobs ColumnWindows.checkedFull) a)
    (Selected.enough sizes_run
    (Selected.restrict New42.before MoreRowWindows.checkedMore)
    (Selected.restrict New42.before MoreColumnWindows.checkedMore) b)

theorem either (e : Joint.Covered ∨ Run28) : Upper 83 :=
  e.elim Joint.one_run_suffices standalone

theorem missing (big : Lower 84) :
    ¬Joint.Covered ∧ ¬Run28 ∧ ¬Other ∧ HasReal Full157.jobs 5409 :=
  ⟨fun h => upper_iff.mp (Joint.one_run_suffices h) big,
    fun h => upper_iff.mp (standalone h) big,(consequence84 big).1,Full157.forced_extra big⟩

#check standalone
#print axioms standalone
#check together
#print axioms together
#check either
#print axioms either
#print axioms missing
end Grid7.Parallel