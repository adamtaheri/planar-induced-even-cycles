# Reproduce the checks

**Version 4.1.1 · 28 December 2026 UTC**

This revision updates attribution only. The Lean sources, toolchain and replay script are byte-identical to v4.1. The proof checks below are from that version.

The instructions below were tested on Linux x86-64. Start in a clean, writable copy of the package root. Keep the original file names and LF line endings.

## Lean proof

Use [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1), commit `6be762c4573d467cf3159beda61a8e74cc269a36`, with its matching standard library and binaries. Put the extracted distribution’s `bin` directory first on `PATH`. The `lean-toolchain` file records the version for Elan. There are no Mathlib or third-party Lean packages. The script uses only the Python standard library. Use Python 3.10 or newer with assertions enabled. The tested version was 3.12.14.

The Linux archive `lean-4.37.1-linux.tar.zst` used for verification had SHA-256 `dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1`. The toolchain is obtained separately. All following checks run locally.

```sh
sha256sum -c SHA256SUMS
lean --version
python3 -I replay.py --fresh
```

The script prints the path to a new build directory. It compiles all 62 project modules needed for the theorem, treating warnings as errors. It checks the type below and asks Lean for the types and axioms of 471 named theorems.

```lean
import PlanarTopTwo
example : ∀ k : Nat, 3 ≤ k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ∃ p : Even.Profile, Even.TopTwo Even.Host.planar k n p :=
  Even.planarTopTwo
#print axioms Even.planarTopTwo
```

The final theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`. Every audited axiom list lies within that set. The script runs `leanchecker` on all 62 modules and `leanchecker -v --fresh PlanarTopTwo` on the complete import closure from an empty environment. The run ends with `All requested checks passed.` Inspect the generated `theorems.tsv`, `declarations.txt`, `axioms.txt` and `Audit.lean` in the build directory.

## Optional export check

After exactly one replay in a clean directory, the following shell commands select its compiled modules. If several build directories exist, use the one printed by the replay.

```sh
set -eu
set -- "$PWD"/build-*/olean
test "$#" -eq 1 && test -d "$1" || exit 1
export LEAN_PATH="$1" LEAN_NUM_THREADS=2
leanexport PlanarTopTwo -- Even.planarTopTwo > endpoint.ndjson
sha256sum endpoint.ndjson
leanchecker --from-export endpoint.ndjson
leanchecker-paranoid --from-export endpoint.ndjson
```

The fresh replay passed on the date above. Both kernel binaries in the Lean distribution accepted the export. The Lean export (format 3.1.0) was 38,522,633 bytes, SHA-256 `09300785a48325f0817b20e05609212437298dfc7353286a0332545b3eb76f98`. This matches the export previously checked with Nanoda 0.4.31. The commands above use Lean’s checkers only. Nanoda was not rerun for this package.

## Read the formal statement

| Source | Meaning |
| --- | --- |
| [PlanarTopTwo](proof/PlanarTopTwo.lean) and [Main](proof/Main.lean) | The threshold may depend on the fixed length. The same balanced profile works for every eligible host of order $n$. Both values are attained and distinct. |
| [HostCycle](proof/HostCycle.lean) and [Host](proof/Host.lean) | Counts vertex sets using connectedness and induced degree two. The equality predicates allow any valid presentation. |
| [Balance](proof/Balance.lean), [TopTwo](proof/TopTwo.lean) and [Stability](proof/Stability.lean) | The product, gap, smoothing tie, single cross edge, two bounds and both converses. |
| [Branches](proof/Branches.lean), [ForkModels](proof/ForkModels.lean) and [Fan](proof/Fan.lean) | Forbidden minors, the required sparsity consequences and membership of the two example graphs. |
| [SparseStability](proof/SparseStability.lean) | Discrete stability discharges the remaining counting hypothesis. |

The formal predicate excludes ordinary minors using disjoint connected branch sets. The passage to drawings relies on Wagner’s theorem, as explained in Appendix C. The kernel checks do not verify that external theorem or the separate real-weight proof.

## Manuscript

Use a configured TeX Live installation with pdfLaTeX, Latin Modern, AMS fonts and packages, geometry, fancyhdr, xcolor and hyperref. The tested Debian packages were `texlive-base`, `texlive-latex-base`, `texlive-latex-recommended` and `texlive-fonts-recommended` at `2024.20250309-1`, plus `lmodern` at `2.005-1`. The engine was pdfTeX 1.40.26.

```sh
sh render.sh
```

The script uses two passes with shell escape disabled and prints the path to a new 13-page PDF. Compare it with [the supplied PDF](paper/SaveryEven.pdf). Other font or TeX installations may yield different PDF bytes.
