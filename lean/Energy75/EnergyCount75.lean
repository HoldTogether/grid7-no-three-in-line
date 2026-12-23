-- EN | Sum the collision count first by projection and then by ordered point pair.
import EnergyDense75
namespace Grid7.Direct.Energy
open Grid7.Direct.Width
set_option maxHeartbeats 7600000
set_option maxRecDepth 68000
set_option Elab.async false

def countPairs (s : Sites) (f : Point → Point → Nat) := mass s (fun b=>mass s (fun a=>f a b))

variable {s : Sites}

theorem pairsPlus (f g : Point → Point → Nat) :
    countPairs s (fun a b=>f a b+g a b)=countPairs s f+countPairs s g := by
  unfold countPairs
  simp only [plusMass]
theorem pairsTimes (k : Nat) (f : Point → Point → Nat) :
    countPairs s (fun a b=>k*f a b)=k*countPairs s f := by
  unfold countPairs
  simp only [timesMass]
theorem pairsFixed (k : Nat) :
    countPairs s (fun _ _=>k)=s.length*(s.length*k) := by
  unfold countPairs
  simp only [fixedMass]
theorem diagonal (nd : s.Nodup) :
    countPairs s (fun a b=>if a=b then 1 else 0)=s.length := by
  have h:=fixedMass s 1
  rw [Nat.mul_one] at h
  apply Eq.trans _ h
  apply massEq
  intro p hp
  exact uniqueRate nd hp

def spectrum (s : Sites) (u : Normal) := coincidence s (residue u)

theorem total :
    countPairs s (fun a b=>mass dense (fun u=>eqN (residue u a) (residue u b)))=
      mass dense (spectrum s) := by
  unfold countPairs
  change _=mass dense (fun u=>mass s fun b=>mass s (fun a=>eqN (residue u a) (residue u b)))
  rw [exchange dense s (fun u b=>mass s (fun a=>eqN (residue u a) (residue u b)))]
  apply massEq
  intro b _
  exact exchange s dense (fun a u=>eqN (residue u a) (residue u b))

def fromX (p : Point) := p.x.val
def fromY (p : Point) := p.y.val
def fromZ (p : Point) := p.z.val

-- EN | The diagonal contribution uses distinctness of the input list. A pair of equal
-- EN | coordinates identifies an axis-parallel line.
theorem sumIdentity (d : s.Nodup) :
    mass dense (spectrum s)+7*(coincidence s xy+coincidence s xz+coincidence s yz)=
    s.length*(s.length*5)+(coincidence s fromX+coincidence s fromY+coincidence s fromZ)+
      49*s.length := by
  have t:=congrArg (countPairs s) (funext fun a=>funext fun b=>formula a b)
  simp only [pairsPlus,pairsTimes,pairsFixed,diagonal d,total] at t
  exact t

theorem twoXY (good : Legal s) : thin s xy := by
  apply thinOf good
  intro p _ q _ r _ i j
  unfold xy plane at i j
  have h : q.x.val=p.x.val ∧ q.y.val=p.y.val ∧ r.x.val=p.x.val ∧ r.y.val=p.y.val := by omega
  simp [Collinear,h.1,h.2.1,h.2.2.1,h.2.2.2]
theorem twoXZ (good : Legal s) : thin s xz := by
  apply thinOf good
  intro p _ q _ r _ i j
  unfold xz plane at i j
  have h : q.x.val=p.x.val ∧ q.z.val=p.z.val ∧ r.x.val=p.x.val ∧ r.z.val=p.z.val := by omega
  simp [Collinear,h.1,h.2.1,h.2.2.1,h.2.2.2]
theorem twoYZ (good : Legal s) : thin s yz := by
  apply thinOf good
  intro p _ q _ r _ i j
  unfold yz plane at i j
  have h : q.y.val=p.y.val ∧ q.z.val=p.z.val ∧ r.y.val=p.y.val ∧ r.z.val=p.z.val := by omega
  simp [Collinear,h.1,h.2.1,h.2.2.1,h.2.2.2]

-- EN | Combine three lower bounds of 805 with three upper bounds of 149 to get 31086.
theorem totalFloor (good : Legal s) (n : s.length=75) :
    31086≤mass dense (spectrum s) := by
  have a:=profile (f:=fromX) n (fun p _=>p.x.isLt)
  have b:=profile (f:=fromY) n (fun p _=>p.y.isLt)
  have c:=profile (f:=fromZ) n (fun p _=>p.z.isLt)
  have d:=column n (fun p _=>by unfold xy plane; omega) (twoXY good)
  have e:=column n (fun p _=>by unfold xz plane; omega) (twoXZ good)
  have f:=column n (fun p _=>by unfold yz plane; omega) (twoYZ good)
  have t:=sumIdentity good.1
  rw [n] at t
  omega

-- EN | Every count is odd. A failure at 865 would bound all 36 summands by 863.
theorem hasBig (good : Legal s) (n : s.length=75) :
    ∃ u∈dense, 865≤spectrum s u := by
  apply Classical.byContradiction
  intro h
  have b : mass dense (spectrum s) ≤ mass dense (fun _=>863) := by
    apply massLe
    intro u v
    have a : ¬865≤spectrum s u:=fun k=>h ⟨u,v,k⟩
    have q:=odd (f:=residue u) (r:=7) n (fun _ _=>Nat.mod_lt _ (by decide))
    unfold spectrum at a ⊢
    omega
  have t:=totalFloor good n
  rw [fixedMass,nDense] at b
  omega
#print axioms sumIdentity
#print axioms totalFloor
#print axioms hasBig
end Grid7.Direct.Energy
