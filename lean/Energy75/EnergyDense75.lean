-- EN | Use all 36 normals (1,b,c) with b and c nonzero modulo seven. Modular arithmetic groups
-- EN | sites without changing the geometric condition.
import EnergyMath75
namespace Grid7.Direct.Energy
open Grid7.Direct.Width
set_option maxHeartbeats 17200000
set_option maxRecDepth 72000
set_option Elab.async false

abbrev Normal := Nat × Nat
def dense : List Normal := ([1,2,3,4,5,6] : List Nat).flatMap
  (fun b=>[1,2,3,4,5,6].map (fun c=>(b,c)))

theorem nDense : dense.length=36 := by decide +kernel
theorem nonzero : ∀ u∈dense, 1≤u.1 ∧ u.1<7 ∧ 1≤u.2 ∧ u.2<7 := by decide +kernel

def dot (u : Normal) (x y z : Nat) := (x + u.1*y + u.2*z)%7
def residue (u : Normal) (p : Point) := dot u p.x.val p.y.val p.z.val
def plane (a b : D) := 7*a.val+b.val
def off (a b : D) : D := ⟨(a.val+7-b.val)%7, Nat.mod_lt _ (by decide)⟩

theorem table : ∀ x y z : D,
    mass dense (fun u=>eqN (dot u x.val y.val z.val) 0) +
        7*(eqN (plane x y) 0+eqN (plane x z) 0+eqN (plane y z) 0) =
    5+(eqN x.val 0+eqN y.val 0+eqN z.val 0)+
      49*(if x.val=0 ∧ y.val=0 ∧ z.val=0 then 1 else 0) := by
  decide +kernel

theorem flat (u : Normal) (a b c : Nat) :
    dot u (a%7) (b%7) (c%7)=dot u a b c := by
  unfold dot
  have fm (v w : Nat) : (v*(w%7))%7=(v*w)%7 := by
    rw [Nat.mul_mod v (w%7) 7,Nat.mul_mod v w 7,Nat.mod_mod]
  rw [Nat.add_mod (a%7+u.1*(b%7)) _ 7,Nat.add_mod (a+u.1*b) _ 7,fm,
    Nat.add_mod (a%7) (u.1*(b%7)) 7,Nat.add_mod a (u.1*b) 7,fm,Nat.mod_mod]

theorem equalCode (u : Normal) (a b : Point) :
    eqN (residue u a) (residue u b) =
      eqN (dot u (off a.x b.x).val (off a.y b.y).val (off a.z b.z).val) 0 := by
  have e (k : Nat) (p q : D) :
      k*(p.val+7-q.val)+k*q.val=k*p.val+k*7 := by
    rw [←Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_add]
  have y:=e u.1 a.y b.y
  have z:=e u.2 a.z b.z
  unfold residue eqN off
  rw [flat]
  unfold dot
  split <;> split <;> omega

theorem colorOff (a b : D) :
    eqN (off a b).val 0=eqN a.val b.val := by
  have h : (a.val+7-b.val)%7=0 ↔ a.val=b.val := by omega
  simp only [eqN,off,h]

theorem planeOff (a b c d : D) :
    eqN (plane (off a b) (off c d)) 0=eqN (plane a c) (plane b d) := by
  have h : 7*((a.val+7-b.val)%7)+(c.val+7-d.val)%7=0 ↔ 7*a.val+c.val=7*b.val+d.val := by omega
  by_cases e : 7*a.val+c.val=7*b.val+d.val <;> simp only [eqN,plane,off,h,e,↓reduceIte] <;> rfl

def xy (a : Point) := plane a.x a.y
def xz (a : Point) := plane a.x a.z
def yz (a : Point) := plane a.y a.z

theorem sameOff (a b : Point) :
    (off a.x b.x).val=0 ∧ (off a.y b.y).val=0 ∧ (off a.z b.z).val=0 ↔ a=b := by
  cases a; cases b
  simp only [Point.mk.injEq,off,Fin.ext_iff]
  omega

-- EN | When the coordinate difference has 0, 1, 2 or 3 zero entries, the corresponding
-- EN | multiplicities are 5, 6, 0 and 36.
theorem formula (a b : Point) :
    mass dense (fun u=>eqN (residue u a) (residue u b))+
       7*(eqN (xy a) (xy b)+eqN (xz a) (xz b)+eqN (yz a) (yz b))=
    5+(eqN a.x.val b.x.val+eqN a.y.val b.y.val+eqN a.z.val b.z.val)+
       49*(if a=b then 1 else 0) := by
  have z:=table (off a.x b.x) (off a.y b.y) (off a.z b.z)
  simp only [planeOff,colorOff,sameOff] at z
  simp only [equalCode]
  exact z
#print axioms formula
end Grid7.Direct.Energy
