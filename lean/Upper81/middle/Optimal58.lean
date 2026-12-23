import Prices
import New42

namespace Grid7.Prices58
open Template Certificate Census Replay Bridge Prices
set_option maxHeartbeats 0
set_option maxRecDepth 170000
set_option Elab.async false

/-- Each of these 58 height profiles has total 83. A permitted test
covers at most one of them, and the assigned weight does not exceed the
number of pairs required by the test's fixed order. -/
def items : List Item := [
  ⟨[13,12,12,9,12,13,12],922014440⟩,
  ⟨[13,13,11,10,11,13,12],30349528⟩,
  ⟨[13,13,10,12,11,12,12],922014440⟩,
  ⟨[13,13,10,12,10,12,13],30349528⟩,
  ⟨[13,12,10,12,12,12,12],922014440⟩,
  ⟨[13,13,12,8,13,13,11],30349528⟩,
  ⟨[13,12,13,12,10,11,12],922014440⟩,
  ⟨[13,12,11,13,10,12,12],30349528⟩,
  ⟨[13,13,9,11,13,12,12],922014440⟩,
  ⟨[13,12,12,10,12,13,11],922014440⟩,
  ⟨[13,13,9,11,13,11,13],30349528⟩,
  ⟨[13,13,11,13,10,11,12],30349528⟩,
  ⟨[13,13,13,9,10,13,12],30349528⟩,
  ⟨[13,13,11,13,9,12,12],30349528⟩,
  ⟨[13,13,9,13,13,10,12],30349528⟩,
  ⟨[13,13,9,12,13,10,13],30349528⟩,
  ⟨[13,13,8,13,13,10,13],30349528⟩,
  ⟨[13,13,13,8,13,12,11],30349528⟩,
  ⟨[13,13,13,12,9,11,12],30349528⟩,
  ⟨[13,12,8,13,13,13,11],30349528⟩,
  ⟨[13,13,8,13,12,13,11],30349528⟩,
  ⟨[12,12,12,12,12,12,11],27975163820⟩,
  ⟨[13,13,10,11,13,11,12],922014440⟩,
  ⟨[13,12,11,13,11,11,12],922014440⟩,
  ⟨[13,13,10,11,12,12,12],922014440⟩,
  ⟨[13,13,11,10,12,13,11],922014440⟩,
  ⟨[13,13,10,12,13,11,11],922014440⟩,
  ⟨[13,13,10,10,12,13,12],922014440⟩,
  ⟨[13,13,10,10,12,12,13],922014440⟩,
  ⟨[13,13,10,10,13,12,12],922014440⟩,
  ⟨[13,12,10,12,11,13,12],922014440⟩,
  ⟨[12,13,10,13,13,10,12],922014440⟩,
  ⟨[13,13,9,12,13,11,12],922014440⟩,
  ⟨[13,13,9,12,13,12,11],922014440⟩,
  ⟨[12,12,11,13,11,12,12],922014440⟩,
  ⟨[13,13,11,10,10,13,13],30349528⟩,
  ⟨[13,13,9,11,12,12,13],30349528⟩,
  ⟨[13,13,10,10,13,11,13],30349528⟩,
  ⟨[13,13,10,13,13,10,11],30349528⟩,
  ⟨[13,13,11,11,10,13,12],30349528⟩,
  ⟨[13,12,13,13,10,11,11],30349528⟩,
  ⟨[13,11,12,11,12,11,13],30349528⟩,
  ⟨[13,13,10,13,11,11,12],30349528⟩,
  ⟨[13,13,9,13,13,11,11],30349528⟩,
  ⟨[13,13,9,11,13,13,11],30349528⟩,
  ⟨[13,12,11,12,10,12,13],30349528⟩,
  ⟨[13,13,9,10,13,12,13],30349528⟩,
  ⟨[12,13,13,10,11,13,11],30349528⟩,
  ⟨[13,12,12,13,9,12,12],30349528⟩,
  ⟨[13,13,13,13,9,11,11],30349528⟩,
  ⟨[13,13,10,12,10,13,12],30349528⟩,
  ⟨[13,13,13,10,10,12,12],30349528⟩,
  ⟨[13,13,9,13,11,11,13],30349528⟩,
  ⟨[12,13,10,13,10,13,12],30349528⟩,
  ⟨[13,12,10,13,11,13,11],30349528⟩,
  ⟨[13,13,12,9,13,12,11],30349528⟩,
  ⟨[12,12,13,9,13,12,12],30349528⟩,
  ⟨[12,13,13,12,10,11,12],30349528⟩]

theorem right83 : items.all (right 83) = true := by decide +kernel
theorem sum83 : items.length = 58 ∧ (items.map Item.weight).sum = 46646720244 := by
  decide +kernel

theorem pay0 : ((jobs.drop 0).take 27).all (priced items plan) = true := by decide +kernel
theorem pay1 : ((jobs.drop 27).take 27).all (priced items plan) = true := by decide +kernel
theorem pay2 : ((jobs.drop 54).take 27).all (priced items plan) = true := by decide +kernel
theorem pay3 : ((jobs.drop 81).take 27).all (priced items plan) = true := by decide +kernel
theorem pay4 : ((jobs.drop 108).take 27).all (priced items plan) = true := by decide +kernel
theorem pay5 : ((jobs.drop 135).take 27).all (priced items plan) = true := by decide +kernel
theorem earlier : jobs.all (priced items plan) = true := by
  have sub : jobs = ((jobs.drop 0).take 27) ++
        ((jobs.drop 27).take 27) ++
        ((jobs.drop 54).take 27) ++
        ((jobs.drop 81).take 27) ++
        ((jobs.drop 108).take 27) ++
        ((jobs.drop 135).take 27) := by decide +kernel
  rw [sub]
  simp only [List.all_append,pay0,pay1,pay2,pay3,pay4,pay5,Bool.true_and]

theorem additional : New42.fresh.all (priced items New42.route) = true := by decide +kernel

theorem lower_of {xs ys : List Job}
    (sizes : sizesOK = true) (a : xs ⊆ jobs) (b : ys ⊆ New42.fresh)
    (cov : CoversN 83 (xs++ys)) :
    58 ≤ xs.length + ys.length ∧
    46646720244 ≤ pairLength plan xs + pairLength New42.route ys := by
  have left : xs.all (priced items plan) = true :=
    List.all_eq_true.mpr fun j h => List.all_eq_true.mp earlier j (a h)
  have right : ys.all (priced items New42.route) = true :=
    List.all_eq_true.mpr fun j h => List.all_eq_true.mp additional j (b h)
  have z := Prices.bound sizes cov right83 left right
  rwa [sum83.1,sum83.2] at z

theorem lower {xs ys : List Job} (a : xs ⊆ jobs) (b : ys ⊆ New42.fresh)
    (cov : CoversN 83 (xs++ys)) :
    58 ≤ xs.length + ys.length ∧
    46646720244 ≤ pairLength plan xs + pairLength New42.route ys :=
  lower_of sizes_run a b cov

theorem attains :
    CoversN 83 Duo82.both ∧ Duo82.both.length = 58 ∧
    pairLength plan Duo82.previous + pairLength New42.route Duo82.fresh = 46646720244 := by
  refine ⟨?_,Duo82.size,?_⟩
  · intro h cap len
    exact coverage13 Duo82.goodIndex Duo82.all_profiles h cap (by omega)
  · rw [Duo82.original_size sizes_run]
    have enough : pairLength New42.route Duo82.fresh = 40659390684 := by
      rw [pairs_ok (p:=New42.route) (js:=Duo82.fresh) sizes_run (by decide +kernel)]
      decide +kernel
    rw [enough]

#check lower
#check attains
#print axioms lower_of
#print axioms lower
#print axioms attains
end Grid7.Prices58
