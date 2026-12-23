-- EN | Exclude masks of cardinality at least 13 before treating the exact size 12 case.
import ParityRead75
namespace Grid7.Direct.ParityBlock
set_option maxHeartbeats 16000000
set_option maxRecDepth 190000
set_option Elab.async false

def weights13 : String := include_str "Bound13-rows.txt"
def aux13 : String := include_str "Bound13-table.txt"
-- EN | This is a compiled evaluation of the data files for the large masks.
theorem closed13 : checkData 13 weights13 aux13=true := by native_decide

-- EN | The first stage leaves the boundary value twelve for the compact certificates.
theorem atMostTwelve {s : Sites} (ok : Legal s) (n : 75≤s.length) :
    (middle s).length≤12 := Nat.le_of_lt_succ (checkDataSound closed13 ok n)

theorem remaining12 : answer75=true ↔
    ∃ s : Sites, Legal s ∧ s.length=75 ∧ (middle s).length≤12 := by
  constructor
  · intro h
    obtain ⟨s,a,b⟩:=yes.mp h
    exact ⟨s,a,b,atMostTwelve a (by omega)⟩
  · rintro ⟨s,a,b,_⟩
    exact yes.mpr ⟨s,a,b⟩

#print axioms closed13
#print axioms atMostTwelve
#print axioms remaining12
end Grid7.Direct.ParityBlock
