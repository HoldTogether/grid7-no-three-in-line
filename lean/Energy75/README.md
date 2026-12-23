# A modulo-seven projection bound for 75 points

Let S consist of 75 distinct points of {0, …, 6}³ with no three on any real line, including unequally spaced triples. After a permutation and reflections of coordinates, at least one of

    x+y+z,   x+y+2z,   x+y+3z,   x+2y+3z     (mod 7)

has residue counts h₀, …, h₆ satisfying **both** ∑ hⱼ² ≥ 865 and max hⱼ − min hⱼ ≥ 7. The first bound gives at least 395 unordered pairs of distinct points in a common class. The four directions concern the transformed set. No invariance of the original set is assumed.

## Proof route

1. [EnergyMath75](EnergyMath75.lean) counts ordered pairs with matching labels, including the diagonal. The result is the sum of the squared class sizes.
2. [EnergyDense75](EnergyDense75.lean) checks all 343 coordinate differences. Among the 36 forms x+by+cz with nonzero b,c modulo seven, the number giving a coincidence is respectively 5, 6, 0 or 36 when 0, 1, 2 or 3 coordinates agree.
3. [EnergyCount75](EnergyCount75.lean) sums these multiplicities. The three single-coordinate counts are each at least 805. Each two-coordinate count is at most 149 by line capacity and parity. The total is at least 31,086. All 36 counts are odd, so one reaches 865.
4. In [EnergyWidth75](EnergyWidth75.lean), `shortWidth` bounds the count by 863 when the range is at most six. The manuscript gives the sharp value 861 separately. The lemma `necessary` applies to the original fixed set.
5. [EnergyFour75](EnergyFour75.lean) proves that grid motions and residue relabelling reduce the 36 directions to four. The final theorem `Grid7.Direct.Energy.fourWays` equates the original existence question with the disjunction of the four restricted questions. The equivalence does not evaluate the decision procedure.

## Verification

Set `LEAN` to the path of the Lean 4.37.0 executable or put that executable on PATH. No Mathlib, GPU or optimizer is needed.

```sh
python -I -X utf8 -u verify_energy.py --quick
python -I -X utf8 -u verify_energy.py --all
```

The first command checks hashes and independently verifies finite arithmetic, including the extremum 861. The second also builds all nine modules from source in an empty temporary directory. It checks the reported dependencies of `fourWays` against `propext`, `Classical.choice` and `Quot.sound`. All proof terms are kernel-checked, without a compiled evaluation assumption or external search premise.

## Checking the edition

Use Python 3.10 or newer with assertions enabled. Run all commands from the unpacked directory. The version pin in `lean-toolchain` is Lean 4.37.0. Each package is self-contained and uses the Lean standard library. Keep the three packages in separate folders. Some module names recur across papers.

- [MODULES.md](MODULES.md) links each module to a short description.
- Lines starting with `-- EN | ` are the added English annotations. Running `python -I -X utf8 check_annotations.py` removes only those lines in memory and compares every recovered file against the archived source hashes in `BASELINE.sha256`.
- `SHA256SUMS` covers the distributed files, apart from itself. Hashes detect accidental changes. The mathematical checks are described above. Any included run logs refer to the original proof build. Line numbers may move in the annotated edition.
