import OrthoData000
import OrthoData001
import OrthoData002
import OrthoData003
import OrthoData011
import OrthoData012
import OrthoData013
import OrthoData022
import OrthoData023
import OrthoData033
import OrthoData111
import OrthoData112
import OrthoData113
import OrthoData122
import OrthoData123
import OrthoData133
import OrthoData222
import OrthoData223
import OrthoData233
import OrthoData333

namespace Grid7.Ortho
open Orient
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

theorem complete (i j k : Nat) (ij : i ≤ j) (jk : j ≤ k) (hk : k ≤ 3) : Batch i j k Plane.full := by
  have last : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases last with rfl|rfl|rfl|rfl
  · have mid : j = 0 := by omega
    rcases mid with rfl
    · have first : i = 0 := by omega
      rcases first with rfl
      · exact Proof000.proved
  · have mid : j = 0 ∨ j = 1 := by omega
    rcases mid with rfl|rfl
    · have first : i = 0 := by omega
      rcases first with rfl
      · exact Proof001.proved
    · have first : i = 0 ∨ i = 1 := by omega
      rcases first with rfl|rfl
      · exact Proof011.proved
      · exact Proof111.proved
  · have mid : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases mid with rfl|rfl|rfl
    · have first : i = 0 := by omega
      rcases first with rfl
      · exact Proof002.proved
    · have first : i = 0 ∨ i = 1 := by omega
      rcases first with rfl|rfl
      · exact Proof012.proved
      · exact Proof112.proved
    · have first : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases first with rfl|rfl|rfl
      · exact Proof022.proved
      · exact Proof122.proved
      · exact Proof222.proved
  · have mid : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases mid with rfl|rfl|rfl|rfl
    · have first : i = 0 := by omega
      rcases first with rfl
      · exact Proof003.proved
    · have first : i = 0 ∨ i = 1 := by omega
      rcases first with rfl|rfl
      · exact Proof013.proved
      · exact Proof113.proved
    · have first : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases first with rfl|rfl|rfl
      · exact Proof023.proved
      · exact Proof123.proved
      · exact Proof223.proved
    · have first : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases first with rfl|rfl|rfl|rfl
      · exact Proof033.proved
      · exact Proof133.proved
      · exact Proof233.proved
      · exact Proof333.proved

theorem obstruction : Obstruction := by
  intro s hs hn i j k ij jk hk x y z
  exact normalized (complete i j k ij jk hk) hs hn (by omega) (by omega) x y z

theorem axis13 {s : List Point} (hs : Legal s) (hn : 84 ≤ s.length) :
    ∃ t : List Point, Legal t ∧ t.length = s.length ∧ ∀ i, height t i ≤ 13 :=
  orient obstruction hs hn

theorem upper91 : Upper 91 := Orient.upper91 obstruction

end Grid7.Ortho
