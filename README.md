![No three in line on the 7 × 7 × 7 grid](site/cover.png)

# No three in line on the 7 × 7 × 7 grid

How many points can you choose from `{0, …, 6}³` if every real line contains at most two? Unequally spaced triples count. [Naoto Nishida’s construction](https://arxiv.org/abs/2612.00585v1) gives **74 points**. These three manuscripts study upper bounds and the constraints any 75-point example would have to satisfy. They leave the existence of such an example open.

**Explore the grid.** Download and extract the repository, then double-click [index.html](index.html) to open the interactive site locally. The same file is the entry point for GitHub Pages.

## Read the results

| Manuscript | Main result | Lean entry points |
| --- | --- | --- |
| [Layer certificates](papers/Upper81.pdf) · [LaTeX](papers/Upper81/main.tex) | The Lean kernel checks the bound of 91. Compiled Lean checks reach 84. The computer-assisted bound of 81 also requires external enumeration. | [Bounds through 84](lean/Upper81/early/AuditBounds.lean) · [Reduction to 81](lean/Upper81/final/Routes82.lean) |
| [The odd subcube](papers/Odd11.pdf) · [LaTeX](papers/Odd11/main.tex) | Any legal set of at least 75 points contains at most 11 points of `{1, 3, 5}³`. Lean checks the certificates using native evaluation. | [Tree checker](lean/Odd11/CompactTree75.lean) · [Final theorem](lean/Odd11/OddEleven75.lean) |
| [Modulo-seven projections](papers/Energy75.pdf) · [LaTeX](papers/Energy75/main.tex) | For any legal 75-point set, one projection puts at least 395 unordered pairs in common residue classes. Its largest and smallest classes differ in size by at least seven. | [Pair count](lean/Energy75/EnergyCount75.lean) · [Four cases](lean/Energy75/EnergyFour75.lean) |

The reduction to 81 leaves an explicit premise, `Grid7.Blanket.Checked`. The external search must exclude all 2,520 prescribed layer profiles. Compiling the reduction alone leaves that premise open. The bound of 84 has no external search premise. Both that proof and the odd-subcube proof trust Lean’s native compiler and runtime.

## Run the checks

From the repository root, use Python 3.10 or later with assertions enabled.

```sh
python -I -B -X utf8 check.py
```

The script checks [Nishida’s 74 points](lean/Upper81/early/Witness.lean), [ten fixed four-layer cases](checks/four_layers.py), [4,320 symmetry classes of odd-subcube patterns](checks/odd_masks.py) and the projection arithmetic. It compares the six examples in the interactive site with their Lean coordinates. The odd-subcube count alone leaves the extension trees to verify.

[Energy75](lean/Energy75/README.md) includes all nine Lean modules. With Lean 4.37.0 on your path, rebuild the kernel proof from the repository root.

```sh
python -I -B -X utf8 lean/Energy75/verify_energy.py --all
```

### Release v1.0.0

[Upper81](lean/Upper81/) and [Odd11](lean/Odd11/) contain selected Lean files for reading. For their missing dependencies and data, download the four files from **Releases → v1.0.0** into one directory.

| File | Contents |
| --- | --- |
| [`SHA256SUMS`](SHA256SUMS) | Expected digests of the three archives |
| `Grid7-Upper81-verification.tar.xz` | Full verification edition, including solver sources and saved search records |
| `Grid7-Odd11-EN.zip` | Lean sources, proof trees and an independent Python checker |
| `Grid7-Energy75-EN.zip` | Standalone copy of the projection proof and verifier |

Replace `PATH` with the directory containing those files.

```sh
python -I -B -X utf8 check.py --assets PATH
```

The script compares the release hashes with this repository, then extracts each archive in a temporary directory and runs its quick checks. Allow at least 3 GB of temporary disk space. For full replay, extract each archive separately and follow its README. The quick checks skip Lean compilation, the odd-subcube proof trees and the GPU searches.

## Context and disclosure

[B. Yu reports an upper bound of 80](https://doi.org/10.5281/zenodo.25471019), stronger than the bound of 81 studied here. This repository makes no record claim and does not independently verify Yu’s search. See also [OEIS A399138](https://oeis.org/A399138), [A. Kudriashov’s computational archive](https://github.com/iwasborninbali/oeis-A399138) and the [layer paper’s references](papers/Upper81/references.tex).

OpenAI’s ChatGPT and Codex were used extensively to explore mathematical arguments, develop and check code and formal proofs, review computational records, and draft and edit the manuscripts.
