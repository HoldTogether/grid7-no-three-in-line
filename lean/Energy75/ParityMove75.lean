-- EN | Coordinate reflections and permutations preserve legality and the all-odd subcube. Words
-- EN | in the generators act on an entire configuration.
import ParityBlock75
namespace Grid7.Direct.ParityBlock
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option Elab.async false

abbrev I := Fin 7
def mirror (i : I) : I := ⟨6-i.val, by omega⟩

def flip (p : Point) : Point := ⟨mirror p.x,p.y,p.z⟩
def yFirst (p : Point) : Point := ⟨p.y,p.x,p.z⟩
def zFirst (p : Point) : Point := ⟨p.z,p.y,p.x⟩

theorem mirror_inv (i : I) : mirror (mirror i) = i := by
  apply Fin.ext
  simp only [mirror]
  omega

theorem flip_inv (p : Point) : flip (flip p) = p := by
  simp [flip,mirror_inv]

theorem transfer {f : Point → Point} (inv : ∀ p, f (f p)=p)
    (col : ∀ a b c, Collinear (f a) (f b) (f c) → Collinear a b c)
    {s : Sites} (ok : Legal s) : Legal (s.map f) := by
  have inj : ∀ ⦃p q⦄, f p=f q → p=q := by
    intro p q h
    rw [←inv p,←inv q,h]
  refine ⟨ok.1.map f (fun _ _ h y => h (inj y)), ?_⟩
  intro a ha b hb c hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  intro ab ac bc co
  exact ok.2 u hu v hv w hw (fun e => ab (congrArg f e))
    (fun e => ac (congrArg f e)) (fun e => bc (congrArg f e)) (col _ _ _ co)

theorem flipped {s : Sites} (ok : Legal s) : Legal (s.map flip) := by
  refine transfer flip_inv ?_ ok
  intro a b c h
  have e (p : Point) : ((mirror p.x).val : Int) = 6 - p.x.val := by
    simp only [mirror]
    omega
  simp only [Collinear,flip,e] at *
  grind

def gen (i : Nat) : Point → Point :=
  if i=0 then flip else if i=1 then yFirst else zFirst

theorem genLegal (i : Nat) {s : Sites} (h : Legal s) : Legal (s.map (gen i)) := by
  unfold gen
  split
  · exact flipped h
  split
  · refine transfer (fun _=>rfl) ?_ h
    intro a b c g
    simp only [Collinear,yFirst] at *
    grind
  · refine transfer (fun _=>rfl) ?_ h
    intro a b c g
    simp only [Collinear,zFirst] at *
    grind

theorem genRed (i : Nat) (p : Point) : colour (gen i p)=red ↔ colour p=red := by
  unfold gen
  split
  · simp only [colour,red,bit,flip,mirror,Prod.mk.injEq,Fin.ext_iff]
    omega
  split
  · simp only [colour,red,yFirst,Prod.mk.injEq]
    grind
  · simp only [colour,red,zFirst,Prod.mk.injEq]
    grind

def move : List Nat → Sites → Sites
  | [],s => s
  | i::w,s => move w (s.map (gen i))

-- EN | Apply the one-step invariants successively along the word.
theorem moveOk (w : List Nat) (s : Sites) (ok : Legal s) :
    Legal (move w s) ∧ (move w s).length=s.length ∧
    middle (move w s) = move w (middle s) := by
  induction w generalizing s with
  | nil => exact ⟨ok,rfl,rfl⟩
  | cons i w ih =>
    obtain ⟨a,b,c⟩:=ih _ (genLegal i ok)
    have d : middle (s.map (gen i)) = (middle s).map (gen i) := by
      simp only [middle,twoPart,List.filter_map,Function.comp_def,genRed]
    exact ⟨a,b.trans (List.length_map _), c.trans (congrArg (move w) d)⟩

#print axioms genLegal
#print axioms genRed
#print axioms moveOk
end Grid7.Direct.ParityBlock
