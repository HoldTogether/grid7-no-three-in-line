-- EN | Reduce the 36 normals to four representatives by a cube motion and a permutation of
-- EN | residue labels.
import EnergyWidth75
import ParityMove75
namespace Grid7.Direct.Energy
open Grid7.Direct.Width
open Grid7.Direct.ParityBlock
set_option maxHeartbeats 25000000
set_option maxRecDepth 72500
set_option Elab.async false

def turns : List Nat → Point → Point
  | [],p => p
  | h::l,p => turns l (gen h p)

theorem moves (w : List Nat) (s : Sites) : ParityBlock.move w s=s.map (turns w) := by
  induction w generalizing s with
  | nil => simp [turns,ParityBlock.move]
  | cons h w ih =>
    rw [ParityBlock.move,ih,List.map_map]
    rfl

structure Route where
  destination : Normal
  factor : Nat
  shift : Nat
  word : List Nat

def how : Normal → Route
  | (1,1) => ⟨(1,1),1,0,[]⟩
  | (1,2) => ⟨(1,2),1,0,[]⟩
  | (1,3) => ⟨(1,3),1,0,[]⟩
  | (1,4) => ⟨(1,3),6,5,[0,1,0]⟩
  | (1,5) => ⟨(1,2),6,5,[0,1,0]⟩
  | (1,6) => ⟨(1,1),1,6,[2,0]⟩
  | (2,1) => ⟨(1,2),1,0,[1,2]⟩
  | (2,2) => ⟨(1,3),4,4,[0,2]⟩
  | (2,3) => ⟨(2,3),1,0,[]⟩
  | (2,4) => ⟨(2,3),4,4,[0,2,1]⟩
  | (2,5) => ⟨(1,3),4,3,[0,2,0]⟩
  | (2,6) => ⟨(1,2),1,6,[1,2,0]⟩
  | (3,1) => ⟨(1,3),1,0,[1,2]⟩
  | (3,2) => ⟨(2,3),5,5,[0,1]⟩
  | (3,3) => ⟨(1,2),5,5,[0,2]⟩
  | (3,4) => ⟨(1,2),5,4,[0,2,0]⟩
  | (3,5) => ⟨(2,3),3,0,[2]⟩
  | (3,6) => ⟨(1,3),1,6,[1,2,0]⟩
  | (4,1) => ⟨(1,3),1,4,[1,0,2]⟩
  | (4,2) => ⟨(2,3),4,4,[0,2]⟩
  | (4,3) => ⟨(1,2),2,6,[2,0]⟩
  | (4,4) => ⟨(1,2),2,0,[2]⟩
  | (4,5) => ⟨(2,3),2,0,[1]⟩
  | (4,6) => ⟨(1,3),6,6,[0,1,2]⟩
  | (5,1) => ⟨(1,2),1,5,[1,0,2]⟩
  | (5,2) => ⟨(1,3),3,6,[2,0]⟩
  | (5,3) => ⟨(2,3),3,0,[2,1]⟩
  | (5,4) => ⟨(2,3),6,6,[0]⟩
  | (5,5) => ⟨(1,3),3,0,[2]⟩
  | (5,6) => ⟨(1,2),6,6,[0,1,2]⟩
  | (6,1) => ⟨(1,1),1,6,[1,0]⟩
  | (6,2) => ⟨(1,2),1,6,[1,0]⟩
  | (6,3) => ⟨(1,3),1,6,[1,0]⟩
  | (6,4) => ⟨(1,3),6,6,[0]⟩
  | (6,5) => ⟨(1,2),6,6,[0]⟩
  | (6,6) => ⟨(1,1),6,6,[0]⟩
  | _ => ⟨(1,1),1,0,[]⟩

def relabel (v : Route) (i : Nat) := (v.factor*i+v.shift)%7

def four : List Normal := [(1,1),(1,2),(1,3),(2,3)]

-- EN | Check every table entry on the whole domain of grid points.
theorem routeWorks : ∀ u∈dense, (how u).destination∈four ∧
    (∀ i j : Fin 7, relabel (how u) i.val = relabel (how u) j.val ↔ i.val=j.val) ∧
    ∀ x y z : Fin 7, residue (how u).destination (turns (how u).word ⟨x,y,z⟩) =
      relabel (how u) (residue u ⟨x,y,z⟩) := by
  decide +kernel

theorem transferCode {u : Normal} (d : u∈dense) (p q : Point) :
    eqN (residue (how u).destination (turns (how u).word q))
       (residue (how u).destination (turns (how u).word p))=
    eqN (residue u q) (residue u p) := by
  obtain ⟨_,inject,ok⟩:=routeWorks u d
  have a (x : Point) : residue (how u).destination (turns (how u).word x) =
      relabel (how u) (residue u x):=ok x.x x.y x.z
  have v : relabel (how u) (residue u q)=relabel (how u) (residue u p) ↔
      residue u q=residue u p :=
    inject ⟨_,Nat.mod_lt _ (by decide : 0<7)⟩ ⟨_,Nat.mod_lt _ (by decide : 0<7)⟩
  rw [a,a]
  unfold eqN
  by_cases t : residue u q=residue u p
  · simp [t]
  simp [t,mt v.mp t]

-- EN | Relabelling preserves which ordered pairs coincide, hence also the sum of squares.
theorem transferSpectrum {u : Normal} (d : u∈dense) (s : Sites) :
    spectrum (ParityBlock.move (how u).word s) (how u).destination = spectrum s u := by
  rw [moves]
  simp only [spectrum,coincidence,mass,List.map_map,Function.comp_def,transferCode d]

-- EN | The forward implication may move the witness. The reverse implication forgets the extra
-- EN | constraints.
theorem fourWays : answer75=true ↔
    ∃ u∈four, ∃ s : Sites, Legal s ∧ s.length=75 ∧ Strong s u := by
  constructor
  · intro h
    obtain ⟨u,v,s,ok,n,b,_⟩:=reduction.mp h
    obtain ⟨l,e,_⟩:=moveOk (how u).word s ok
    have j:=e.trans n
    refine ⟨_,(routeWorks u v).1,_,l,j,wide j ?_⟩
    rw [transferSpectrum v]
    exact b
  · rintro ⟨_,_,s,a,b,_⟩
    exact yes.mpr ⟨s,a,b⟩

#print axioms routeWorks
#print axioms transferSpectrum
#print axioms fourWays
end Grid7.Direct.Energy
