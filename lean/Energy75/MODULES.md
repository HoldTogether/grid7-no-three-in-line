# Lean source guide

Use the proof route in [README.md](README.md) to find the main result. The index also covers supporting modules and generated data.

| Module | Role |
|---|---|
| [Direct75](Direct75.lean) | Grid points, legality and the finite decision problem for 75 points. See yes and no for the exact meaning of the Boolean answer. |
| [EnergyCount75](EnergyCount75.lean) | Sum the collision count first by projection and then by ordered point pair. |
| [EnergyDense75](EnergyDense75.lean) | Use all 36 normals (1,b,c) with b and c nonzero modulo seven. Modular arithmetic groups sites without changing the geometric condition. |
| [EnergyFour75](EnergyFour75.lean) | Reduce the 36 normals to four representatives by a cube motion and a permutation of residue labels. |
| [EnergyMath75](EnergyMath75.lean) | Relate ordered coincidences to the sum of squared bin counts, including all diagonal pairs. |
| [EnergyWidth75](EnergyWidth75.lean) | Turn the high collision count into a large spread between two residue classes of the same projection. |
| [ParityBlock75](ParityBlock75.lean) | Coordinate parity partitions the grid into eight classes. The middle class consists of the 27 sites whose three zero-based coordinates are odd. |
| [ParityMove75](ParityMove75.lean) | Coordinate reflections and permutations preserve legality and the all-odd subcube. Words in the generators act on an entire configuration. |
| [WidthBoard75](WidthBoard75.lean) | Finite counting tools for grouping grid points by a bounded integer-valued function. |
