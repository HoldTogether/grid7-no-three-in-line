-- EN | Final assembly of the odd-subcube theorem. The compact blocks cover exactly twelve odd
-- EN | sites. ParityFinal75 handles larger masks.
import PCBlockA000
import PCBlockA001
import PCBlockA002
import PCBlockA003
import PCBlockA004
import PCBlockA005
import PCBlockA006
import PCBlockA007
import PCBlockA008
import PCBlockA009
import PCBlockA010
import PCBlockA011
import PCBlockA012
import PCBlockA013
import PCBlockA014
import PCBlockA015
import PCBlockA016
import PCBlockA017
import PCBlockA018
import PCBlockA019
import PCBlockA020
import PCBlockA021
import PCBlockA022
import PCBlockA023
import PCBlockA024
import PCBlockA025
import PCBlockA026
import PCBlockA027
import PCBlockA028
import PCBlockA029
import PCBlockA030
import PCBlockA031
import PCBlockB000
import PCBlockB001
import PCBlockB002
import PCBlockB003
import PCBlockB004
import PCBlockB005
import PCBlockB006
import PCBlockC000
import PCBlockC001
import PCBlockD000
import PCBlockE000
import PCBlockE001
import PCBlockE002
import PCBlockE003
import PCBlockZ000
import PCBlockZ001
import AtlasProof75
namespace Grid7.Direct.ParityBlock.Compact
set_option maxHeartbeats 38000000
set_option maxRecDepth 195000
set_option Elab.async false

def processed : List Nat := (((((listPCBlockA000 ++ (listPCBlockA001 ++ listPCBlockA002)) ++ (listPCBlockA003 ++ (listPCBlockA004 ++ listPCBlockA005))) ++ ((listPCBlockA006 ++ (listPCBlockA007 ++ listPCBlockA008)) ++ (listPCBlockA009 ++ (listPCBlockA010 ++ listPCBlockA011)))) ++ (((listPCBlockA012 ++ (listPCBlockA013 ++ listPCBlockA014)) ++ (listPCBlockA015 ++ (listPCBlockA016 ++ listPCBlockA017))) ++ ((listPCBlockA018 ++ (listPCBlockA019 ++ listPCBlockA020)) ++ (listPCBlockA021 ++ (listPCBlockA022 ++ listPCBlockA023))))) ++ ((((listPCBlockA024 ++ (listPCBlockA025 ++ listPCBlockA026)) ++ (listPCBlockA027 ++ (listPCBlockA028 ++ listPCBlockA029))) ++ ((listPCBlockA030 ++ (listPCBlockA031 ++ listPCBlockB000)) ++ (listPCBlockB001 ++ (listPCBlockB002 ++ listPCBlockB003)))) ++ (((listPCBlockB004 ++ (listPCBlockB005 ++ listPCBlockB006)) ++ (listPCBlockC000 ++ (listPCBlockC001 ++ listPCBlockD000))) ++ ((listPCBlockE000 ++ (listPCBlockE001 ++ listPCBlockE002)) ++ (listPCBlockE003 ++ (listPCBlockZ000 ++ listPCBlockZ001))))))
-- EN | Merge the 48 checked lists. Their ordering need not coincide with the atlas order.
theorem blocks : Excluded processed :=
  (merge (merge (merge (merge (merge excludesPCBlockA000 (merge excludesPCBlockA001 excludesPCBlockA002)) (merge excludesPCBlockA003 (merge excludesPCBlockA004 excludesPCBlockA005))) (merge (merge excludesPCBlockA006 (merge excludesPCBlockA007 excludesPCBlockA008)) (merge excludesPCBlockA009 (merge excludesPCBlockA010 excludesPCBlockA011)))) (merge (merge (merge excludesPCBlockA012 (merge excludesPCBlockA013 excludesPCBlockA014)) (merge excludesPCBlockA015 (merge excludesPCBlockA016 excludesPCBlockA017))) (merge (merge excludesPCBlockA018 (merge excludesPCBlockA019 excludesPCBlockA020)) (merge excludesPCBlockA021 (merge excludesPCBlockA022 excludesPCBlockA023))))) (merge (merge (merge (merge excludesPCBlockA024 (merge excludesPCBlockA025 excludesPCBlockA026)) (merge excludesPCBlockA027 (merge excludesPCBlockA028 excludesPCBlockA029))) (merge (merge excludesPCBlockA030 (merge excludesPCBlockA031 excludesPCBlockB000)) (merge excludesPCBlockB001 (merge excludesPCBlockB002 excludesPCBlockB003)))) (merge (merge (merge excludesPCBlockB004 (merge excludesPCBlockB005 excludesPCBlockB006)) (merge excludesPCBlockC000 (merge excludesPCBlockC001 excludesPCBlockD000))) (merge (merge excludesPCBlockE000 (merge excludesPCBlockE001 excludesPCBlockE002)) (merge excludesPCBlockE003 (merge excludesPCBlockZ000 excludesPCBlockZ001))))))
#print axioms blocks

-- EN | Connect the merged list with the atlas by a compiled membership check.
theorem viaOrbit : Excluded atlas := transferExclusion blocks (by native_decide)

-- EN | Every legal list of at least 75 distinct grid points contains at most eleven all-odd
-- EN | points.
theorem atMostEleven {s : Sites} (ok : Legal s) (n : 75≤s.length) :
    (middle s).length≤11 :=
  usingAtlas viaOrbit ok n

-- EN | The equivalence restricts a future search. It leaves the Boolean answer unevaluated.
theorem remaining11 : answer75=true ↔
    ∃ s : Sites, Legal s ∧ s.length=75 ∧ (middle s).length≤11 := by
  constructor
  · intro h
    obtain ⟨s,a,b⟩:=yes.mp h
    exact ⟨s,a,b,atMostEleven a (by omega)⟩
  · rintro ⟨s,a,b,_⟩
    exact yes.mpr ⟨s,a,b⟩
#print axioms atMostEleven
#print axioms remaining11
end Grid7.Direct.ParityBlock.Compact
