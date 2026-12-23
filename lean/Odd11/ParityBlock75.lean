-- EN | Coordinate parity partitions the grid into eight classes. The middle class consists of
-- EN | the 27 sites whose three zero-based coordinates are odd.
import Direct75
namespace Grid7.Direct.ParityBlock
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
set_option Elab.async false

abbrev Shade := Fin 2 × Fin 2 × Fin 2
def bit (n : Fin 7) : Fin 2 := ⟨n.val%2,by omega⟩
def colour (p : Point) : Shade := (bit p.x,bit p.y,bit p.z)

def dif (a b : Fin 2) : Int := ((b.val:Int)-a.val)%2
def align (a b c : Shade) : Prop :=
  let x:=dif a.1 b.1
  let y:=dif a.2.1 b.2.1
  let z:=dif a.2.2 b.2.2
  let u:=dif a.1 c.1
  let v:=dif a.2.1 c.2.1
  let w:=dif a.2.2 c.2.2
  x*v%2=y*u%2 ∧ x*w%2=z*u%2 ∧ y*w%2=z*v%2

instance (a b c : Shade) : Decidable (align a b c) := by
  unfold align
  infer_instance

theorem binary : ∀ a b c : Shade, align a b c → a=b ∨ a=c ∨ b=c := by
  have k : ∀ x y z u v w r s t : Fin 2,
      align (x,y,z) (u,v,w) (r,s,t) →
      (x,y,z)=(u,v,w) ∨ (x,y,z)=(r,s,t) ∨ (u,v,w)=(r,s,t) := by decide +kernel
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ ⟨r,s,t⟩
  exact k x y z u v w r s t

theorem mod2 (a b : Fin 7) : dif (bit a) (bit b) = ((b.val:Int)-a.val)%2 := by
  unfold dif bit
  simp only [Int.natCast_emod]
  exact (Int.sub_emod _ _ 2).symm

private theorem reduce {a b c d : Int} (h : a*b=c*d) :
    a%2*(b%2)%2=c%2*(d%2)%2 :=
  (Int.mul_emod a b 2).symm.trans ((congrArg (fun x:Int=>x%2) h).trans (Int.mul_emod c d 2))

theorem twoColours {a b c : Point} (h : Collinear a b c) :
    colour a=colour b ∨ colour a=colour c ∨ colour b=colour c := by
  apply binary
  simp only [align,colour,mod2]
  exact ⟨reduce h.1,reduce h.2.1,reduce h.2.2⟩

def twoPart (s : Sites) (i j : Shade) : Sites :=
  s.filter fun p=>decide (colour p=i ∨ colour p=j)

theorem inside {p : Point} {i j : Shade} {s : Sites} :
    p∈twoPart s i j ↔ p∈s ∧ (colour p=i ∨ colour p=j) := by simp [twoPart]

theorem legal_iff {s : Sites} :
    Legal s ↔ s.Nodup ∧ ∀ i j : Shade, Legal (twoPart s i j) := by
  constructor
  · exact fun h => ⟨h.1,fun i j => h.filter _⟩
  rintro ⟨nd,h⟩
  refine ⟨nd,?_⟩
  intro a ha b hb c hc ab ac bc line
  rcases twoColours line with p|p|p
  · exact (h (colour b) (colour c)).2 a (inside.mpr ⟨ha,.inl p⟩)
      b (inside.mpr ⟨hb,.inl rfl⟩) c (inside.mpr ⟨hc,.inr rfl⟩) ab ac bc line
  · exact (h (colour c) (colour b)).2 a (inside.mpr ⟨ha,.inl p⟩)
      b (inside.mpr ⟨hb,.inr rfl⟩) c (inside.mpr ⟨hc,.inl rfl⟩) ab ac bc line
  · exact (h (colour a) (colour c)).2 a (inside.mpr ⟨ha,.inl rfl⟩)
      b (inside.mpr ⟨hb,.inr p⟩) c (inside.mpr ⟨hc,.inr rfl⟩) ab ac bc line

def red : Shade := (1,1,1)
-- EN | Filter the original list so the cardinality is its list length.
def middle (s : Sites) := twoPart s red red
theorem inMiddle {p : Point} {s : Sites} :
    p∈middle s ↔ p∈s ∧ (p.x.val%2=1 ∧ p.y.val%2=1 ∧ p.z.val%2=1) := by
  simp [middle,inside,colour,bit,red,Fin.ext_iff]

theorem decideViaPairs : answer75=true ↔
    ∃ s : Sites, s.length=75 ∧ s.Nodup ∧ ∀ i j, Legal (twoPart s i j) := by
  rw [yes]
  constructor
  · rintro ⟨s,h,n⟩
    exact ⟨s,n,legal_iff.mp h⟩
  · rintro ⟨s,n,h⟩
    exact ⟨s,legal_iff.mpr h,n⟩

#print axioms binary
#print axioms mod2
#print axioms twoColours
#print axioms legal_iff
#print axioms inMiddle
#print axioms decideViaPairs
end Grid7.Direct.ParityBlock
