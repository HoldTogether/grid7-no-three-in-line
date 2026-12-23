import GridBase

/-!
Nishida's 74-point lower bound in the 7 × 7 × 7 grid.

For an anchor a, compare all later b by the projected slope ΔV/ΔU.
A collinear triple would repeat a slope at its earliest point. The test
multiplies each slope by a fixed common denominator, then keeps its residue
modulo 4093. This can reject good lists, but cannot accept a repeated slope.
The arithmetic checks and the absence of collisions are both kernel-reduced.
-/

namespace Grid7

/-- Coordinates from the supplied Nishida construction, in lexicographic order. -/
def nishida74 : List Point :=
  [⟨0, 0, 5⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨0, 3, 3⟩, ⟨0, 3, 4⟩, ⟨0, 4, 3⟩,
   ⟨0, 4, 6⟩, ⟨0, 5, 0⟩, ⟨0, 6, 4⟩, ⟨1, 0, 0⟩, ⟨1, 0, 2⟩, ⟨1, 1, 4⟩,
   ⟨1, 1, 6⟩, ⟨1, 2, 0⟩, ⟨1, 3, 5⟩, ⟨1, 3, 6⟩, ⟨1, 4, 1⟩, ⟨1, 5, 3⟩,
   ⟨1, 5, 5⟩, ⟨1, 6, 1⟩, ⟨1, 6, 3⟩, ⟨2, 0, 2⟩, ⟨2, 0, 3⟩, ⟨2, 1, 4⟩,
   ⟨2, 1, 5⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩, ⟨2, 4, 1⟩, ⟨2, 5, 1⟩, ⟨2, 5, 5⟩,
   ⟨2, 6, 6⟩, ⟨3, 0, 1⟩, ⟨3, 0, 5⟩, ⟨3, 1, 0⟩, ⟨3, 1, 1⟩, ⟨3, 2, 4⟩,
   ⟨3, 2, 5⟩, ⟨3, 3, 6⟩, ⟨3, 4, 2⟩, ⟨3, 4, 6⟩, ⟨3, 5, 0⟩, ⟨3, 5, 2⟩,
   ⟨3, 6, 3⟩, ⟨3, 6, 4⟩, ⟨4, 0, 4⟩, ⟨4, 1, 2⟩, ⟨4, 1, 5⟩, ⟨4, 2, 1⟩,
   ⟨4, 4, 0⟩, ⟨4, 4, 4⟩, ⟨4, 5, 1⟩, ⟨4, 5, 6⟩, ⟨4, 6, 5⟩, ⟨4, 6, 6⟩,
   ⟨5, 0, 1⟩, ⟨5, 0, 4⟩, ⟨5, 1, 0⟩, ⟨5, 1, 6⟩, ⟨5, 3, 5⟩, ⟨5, 4, 0⟩,
   ⟨5, 5, 3⟩, ⟨5, 6, 1⟩, ⟨6, 0, 0⟩, ⟨6, 0, 3⟩, ⟨6, 1, 3⟩, ⟨6, 2, 4⟩,
   ⟨6, 2, 5⟩, ⟨6, 3, 0⟩, ⟨6, 3, 1⟩, ⟨6, 4, 2⟩, ⟨6, 4, 4⟩, ⟨6, 5, 2⟩,
   ⟨6, 5, 6⟩, ⟨6, 6, 5⟩]

namespace Nishida

private def U (p : Point) := 49 * p.x.val + 7 * p.y.val + p.z.val
private def V (p : Point) := 322 * p.x.val + 8 * p.y.val + p.z.val
private def d (a b : Point) := U b - U a
private def n (a b : Point) := V b - V a

-- Chosen as lcm(1,...,342). We check every needed exact division directly.
private def M : Nat :=
  9526038852427123430850794151273739898733485746054511732314798904744456984674515704902867732025026127958404038991156361035646742858981170236256000

private def scale (a b : Point) := M / d a b
private def key (a b : Point) := scale a b * n a b % 4093

private def Good (a b : Point) : Prop :=
  U a < U b ∧ V a ≤ V b ∧ scale a b * d a b = M

private instance (a b : Point) : Decidable (Good a b) := by
  unfold Good
  infer_instance

private theorem cast_d (a b : Point) (h : U a < U b) :
    (d a b : Int) =
      49 * ((b.x.val : Int) - a.x.val) + 7 * ((b.y.val : Int) - a.y.val) +
      ((b.z.val : Int) - a.z.val) := by
  unfold d
  unfold U at *
  omega

private theorem cast_n (a b : Point) (h : V a ≤ V b) :
    (n a b : Int) =
      322 * ((b.x.val : Int) - a.x.val) + 8 * ((b.y.val : Int) - a.y.val) +
      ((b.z.val : Int) - a.z.val) := by
  unfold n
  unfold V at *
  omega

private theorem projected {a b c : Point} (hb : Good a b) (hc : Good a c)
    (h : Collinear a b c) : d a b * n a c = d a c * n a b := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul, Int.natCast_mul, cast_d a b hb.1, cast_d a c hc.1,
    cast_n a b hb.2.1, cast_n a c hc.2.1]
  unfold Collinear at h
  grind

private theorem same_key {a b c : Point} (hb : Good a b) (hc : Good a c)
    (h : Collinear a b c) : key a b = key a c := by
  have eq : scale a b * n a b = scale a c * n a c := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < M by decide)
    calc
      M * (scale a b * n a b)
          = (scale a c * d a c) * (scale a b * n a b) := by rw [hc.2.2]
      _ = (scale a b * scale a c) * (d a c * n a b) := by ac_rfl
      _ = (scale a b * scale a c) * (d a b * n a c) := by rw [projected hb hc h]
      _ = (scale a b * d a b) * (scale a c * n a c) := by ac_rfl
      _ = M * (scale a c * n a c) := by rw [hb.2.2]
  unfold key
  rw [eq]

-- Bit i of seen records whether a previous point had key i.
private def scan (a : Point) : List Point → Nat → Bool
  | [], _ => true
  | b :: bs, seen =>
    let i := key a b
    decide (Good a b) && (!seen.testBit i && scan a bs (seen ||| (2 ^ i)))

private theorem scan_sound (a : Point) (s : List Point) (seen : Nat)
    (h : scan a s seen = true) :
    (∀ b ∈ s, Good a b ∧ seen.testBit (key a b) = false) ∧
    (∀ b ∈ s, ∀ c ∈ s, key a b = key a c → b = c) := by
  induction s generalizing seen with
  | nil => simp
  | cons p ps ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨tail, inj⟩ := ih _ h.2.2
    have fresh (q : Point) (hq : q ∈ ps) : key a p ≠ key a q := by
      intro e
      have missing := (tail q hq).2
      simp [Nat.testBit_or, e] at missing
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨h.1, h.2.1⟩
      obtain ⟨good, missing⟩ := tail b hb
      rw [Nat.testBit_or] at missing
      exact ⟨good, (Bool.or_eq_false_iff.mp missing).1⟩
    · intro b hb c hc e
      rcases List.mem_cons.mp hb with rfl | hb' <;> rcases List.mem_cons.mp hc with rfl | hc'
      · rfl
      · exact (fresh c hc' e).elim
      · exact (fresh b hb' e.symm).elim
      · exact inj b hb' c hc' e

private def check : List Point → Bool
  | [] => true
  | p :: ps => scan p ps 0 && check ps

private theorem swapFirst {a b c : Point} (h : Collinear a b c) : Collinear b a c := by
  unfold Collinear at *
  grind

private theorem swapLast {a b c : Point} (h : Collinear a b c) : Collinear a c b := by
  unfold Collinear at *
  grind

private theorem sound (s : List Point) (h : check s = true) : Legal s := by
  induction s with
  | nil => simp [Legal, Free]
  | cons p ps ih =>
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨tail, inj⟩ := scan_sound p ps 0 h.1
    obtain ⟨nodup, free⟩ := ih h.2
    have front (b : Point) (hb : b ∈ ps) (c : Point) (hc : c ∈ ps) (bc : b ≠ c) :
        ¬ Collinear p b c := by
      intro col
      exact bc (inj b hb c hc (same_key (tail b hb).1 (tail c hc).1 col))
    refine ⟨List.nodup_cons.mpr ⟨?_, nodup⟩, ?_⟩
    · intro hp
      exact Nat.lt_irrefl _ (tail p hp).1.1
    · intro a ha b hb c hc ab ac bc col
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact front b ((List.mem_cons.mp hb).resolve_left ab.symm)
          c ((List.mem_cons.mp hc).resolve_left ac.symm) bc col
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact front a ha' c ((List.mem_cons.mp hc).resolve_left bc.symm) ac (swapFirst col)
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact front a ha' b hb' ab (swapFirst (swapLast col))
      exact free a ha' b hb' c hc' ab ac bc col

private theorem accepted : check nishida74 = true := by decide +kernel

end Nishida

theorem nishida74_legal : Legal nishida74 :=
  Nishida.sound nishida74 Nishida.accepted

theorem lower74 : Lower 74 :=
  ⟨nishida74, nishida74_legal, by decide⟩

end Grid7
