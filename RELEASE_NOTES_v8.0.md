# Release v8.0 (9 December 2026): census update

All versions (concept DOI): doi:10.5281/zenodo.23400433.

The evidence attachments of this release are on GitHub only.

A positive integer N is a *tile count* if some triangle can be cut into N pairwise congruent triangles (Erdős Problem
634). **The problem is not solved here.** This release has no paper. It lists values of N decided in this project since
v6.0 (18 November 2026) that we had not released, with the evidence.

**Every check described below was made inside the project, by the author and AI assistants. No person outside the
project has read any of these statements, tilings or proofs.**

## What is claimed

505 values with 400 < N ≤ 10⁶: **351 are tile counts, 154 are not.** (966, already noted on v6.0, and the values up to
400, released in v7.0, are not counted.) One row per value: `TABLE_v8.0.tsv`. One of the 154 (732) is proved with computer
assistance and is **not** a Lean theorem.

| verdict | evidence | values |
|---|---|---:|
| tile count | explicit tiling, exact integer check (not Lean) | 351 |
| not a tile count | Lean theorem for that value | 12 |
| not a tile count | one Lean theorem whose hypothesis was evaluated by a Rust program | 141 |
| not a tile count (732) | computer-assisted proof: checked proof stream; Lean formalization in progress, not a Lean theorem | 1 |

**Not all of these are new to the literature.** 127 of the 505 (125 tile counts, 2 exclusions) were published, or
follow from results published by others, before we had published them (below). For the other 378 (226 tile counts,
152 exclusions) we found no earlier publication in the sources we checked. We claim no more than that. 37 of the
exclusions follow from our own theorem published in v6.0 on 18 November 2026 (below).

## Evidence

**Tilings (351).** `witnesses_v8.0.tar` holds one file per value, `witnesses/N.tiling.gz`: N triangles with integer sides
(a, b, c), vertices (X, Y·√D) with rational X, Y. The largest has N = 985,320. `checker/check_tiling.rs` (one file, no
dependencies) checks in integer arithmetic: the number of tiles, that every tile has the sides (a, b, c), that their
convex hull is a triangle, that no two interiors meet and that the areas add up; it also requires three damaged copies
to be rejected. `checker/check_all.sh` runs it on all files. These tilings are not Lean theorems.

**Per-value Lean (12):** 444, 455, 517, 524, 531, 552, 668, 716, 816, 855, 876, 912.
`Erdos634.Draft.Wk101.no_dissection_444`, `…Wk101.no_dissection_455`, and `…WkN.no_dissection_N` for 517, 531, 552,
668, 716, 816, 855, 876, 912, and `…Wk103.no_dissection_524`; each says `CongruentDissection N → False` with no
hypothesis (definitions as printed in the v7.0 notes). Recorded axioms: `propext`, `Classical.choice`, `Quot.sound`.
The search results enter as certificates replayed by the kernel; no search program or SAT solver is trusted. Internal
audits of the statements and reductions exist for all 12. The audit of 531 (9 December, after its module header,
which still says UNAUDITED) found it sound; its kernel replay covered the key modules and one certificate batch
only, not all batches, which rest on their build traces.

**Theorem with a program-evaluated hypothesis (141).** The Lean theorem
`Erdos634.Draft.NSQM.not_tileCount_of_conditionsNSQzFixIso` (public since v6.0) says: if `CN'zFixIso N` holds then N is
not a tile count. For these 141 squarefree values the condition was evaluated by a Rust transcription
(`rust_hypothesis/`), **not by the Lean kernel**: these 141 are not kernel-checked value by value. The program returns
"true" on all 141 and "false" on all 351 tiled values. The list is the rows of that evidence class in the table.
**Audit status of that theorem:** the headers of its new modules (`LeafFixIsoChain.lean`, `LeafFixIsoThm.lean`,
`LeafFixChain.lean`) say UNAUDITED. An internal re-derivation (15 November) checked the new isosceles step and
reproduced its effect; it too calls the new module unaudited. The rest of the chain rests on internal audits of
varying completeness. No outside check.

**732: proved (computer-assisted proof; proof stream verified by `e4bverify`; Lean formalization in progress).** 732 is
not a tile count. This is not a Lean theorem. The proof has two parts.

1. *Reduction (Lean).* `Erdos634.Draft.Wk732.cell732_iff` (`cert732/Wk732Reduction.lean`, built, axioms `propext`,
   `Classical.choice`, `Quot.sound`): 732 is not a tile count if and only if the triangle with sides (1098, 1024, 1024)
   has no dissection into 732 copies of the tile (24, 55, 64) (the case T₂(3,8)). Its module header says UNAUDITED.
2. *That case (computer).* A search program wrote a proof stream that no tiling of that triangle by that tile exists.
   The stream is the asset `cell732.cdt2.zst` (1,349,154,042 bytes), SHA-256
   `46bc8a81edc40864c997bc0d06aaf52cbb0a63c3ddcd6d91abd93f40d6849c87`.
   Checkers that have passed it (9 December): `e4bverify` (on the stored stream) and `e4verify` (the same stream with the
   segment lines removed). Both are exact-arithmetic programs separate from the search program, written in this project;
   `e4bverify` is `e4verify` with a rule for segmented streams, so they are **not independent of each other**. A third,
   separately written checker (`indepq`) had not finished when this was written and is not counted. No outside check.

Lean certification of this case is in progress; until it is finished, 732 is not a Lean theorem and is not counted among
the Lean results.

**Lean sources and build status.** `census_lean_v8.0.tar.gz` holds the 8,552 project files needed by the 12 theorems
that are in neither this repository nor the v7.0 asset. The import closure is 11,239 project modules; a comment-aware
scan finds no `sorry`, `native_decide`, `Lean.ofReduceBool` or `axiom` declaration. All sources but one match the hash
recorded in their build trace (the one, `Wk716Final.lean`, differs by a number in a comment), all build products match
their traces and no import is stale. **Nothing was rebuilt for this release, nothing was built on the public tree, and
no second kernel has replayed it.** Comments were edited in 25 files (internal notes removed); code is unchanged.

## Published or covered by others first

Repository references are to D. Paliy, `DenisUkranian/erdos-634-tilings`; dates are those of his commits. We applied the
stated hypotheses of the results below to our values with our own program; we ran none of the authors' code, and their
proofs are not checked here. The `priority` column of the table names the source value by value.

Tile counts (125 of our 351):

* **D. Paliy, F2 staircase theorem** (20 November 2026): 26 lie in its range (for 174191, 273743 and 825887 he published
  certificate files), and 12 more follow from it by published changes of tile shape (Harries, Zhang, Paliy).
* **D. Paliy's earlier constructions** (30 September to 7 October 2026: equilateral trapezoids, nested corners, the F3
  staircase) and the 2π/3 theorem of **Y. X. Zhang** (arXiv:2512.22696), with the same changes of shape: 72, of which 28
  were also published by nil-commits.
* **nil-commits** (`erdos634-n236`, 25 November 2026): 43 of our tile counts in all (the 28 above and 15 others). 35 of
  our files rebuild constructions stated there, with our own code.

Exclusions (2 of our 154):

* **D. Paliy, 20 November 2026:** 517 (adjacent-alpha manuscript, which needs v ≥ 4; here v = 6), and 455 (his exclusion
  of the equilateral triangle of side 455 with tile (13, 35, 43) closes the one case left after this project's earlier
  arithmetic). For both we give our own Lean theorem.

These are stated by their author at manuscript level, with named inputs. No result of others that we tested covers 732.

**37 exclusions covered by our v6.0 theorem first.** They are in the program-evaluated class above: each follows from
`Erdos634.Draft.NSQM.not_tileCount_of_conditionsNSQzFixIso`, published in v6.0 on 18 November 2026 (the module files
are unchanged), once its condition is evaluated for the value. v6.0 did not list these values; we list them here.
D. Paliy published independent results covering them afterwards: the large-prime-factor theorem (19 November, 26
values) and the prime-product classification (20 November, 11 values). Those are his results, proved by his own
methods.

Also checked: the nil-commits repositories, `maddog107/erdos-634-n284` (covers N ≤ 300 only), and the existence theorems
of M. Beeson, arXiv:1206.2229 (explicit statements as in v5; v6 read only in part). This was not an exhaustive search. A
value may follow from a published theorem that we did not test. The constructions behind many of these tilings are other
people's (see Credits).

## Census

By our count, 51,755 non-squarefree and 545 squarefree N ≤ 10⁶ remain undecided in this project's lists; v6.0 listed
52,045 non-squarefree values. These counts are program outputs of mixed evidence level, and they do **not** take
account of every published result (for example Paliy's exclusions and large-prime theorems of 19 and 20 November).

An atlas for N ≤ 400 is available on the author's site: https://elvec1o.github.io/home/files/e634-atlas-viewer.html

## Credits

* **M. Laczkovich:** classification of the pairs (triangle, tile); junction lemmas.
* **M. Beeson:** tiling theory and constructions, including the 3α+2β = π existence theorems and the hub gluing.
* **M. Beeson and G. Roșu; M. Beeson and Y. X. Zhang:** invariants, lemmas, rationality of triangle tilings.
* **Y. X. Zhang:** the 2π/3 families and gluing constructions.
* **D. Paliy:** the alpha-isosceles construction; trapezoid, nested-corner and staircase constructions; prime-product,
  large-prime-factor and adjacent-alpha exclusions; reductions.
* **B. Herdt:** macro-dissection layouts, including the 143-tile layout used by lifts.
* **J. P. Harries:** tilings and row constructions.
* **nil-commits:** the 43 tile counts of 25 November. **maddog107:** the census up to 300.
* **A. Soifer; S. L. Snover** (with C. Waiveris and J. K. Williams): classical constructions and rep-tilings.
* **CaDiCaL:** A. Biere and coauthors. **IPASIR-UP:** K. Fazekas and coauthors. Used to find certificates; not trusted.

The work was carried out with the assistance of Claude (Anthropic), under the author's direction.

## How to check

Unpack the support archive first; it holds the table, the checkers, the Rust program and the files for 732.

Tilings (needs only `rustc` and `gzip`):

```
tar -xzf support_v8.0.tar.gz
tar -xf witnesses_v8.0.tar
sh checker/check_all.sh TABLE_v8.0.tsv witnesses
```

Rust hypothesis (after `tar -xzf support_v8.0.tar.gz`):

```
awk -F'\t' '$3 ~ /Rust program/ {print $1}' TABLE_v8.0.tsv > values.txt    # 141 values
rustc -O -C overflow-checks=on -o sqiso rust_hypothesis/sqiso.rs
./sqiso values.txt                                                        # column CNzFixIso must be 1
```

732 (needs `cargo` and `zstd`; our run of `e4bverify` took 32 minutes and about 1.6 GB of memory):

```
cargo build --release --manifest-path cert732/checkers/e4bverify/Cargo.toml
zstd -dcq cell732.cdt2.zst | cert732/checkers/e4bverify/target/release/e4bverify proof 24,55,64 1098,1024,1024 -
```

The last line must be `VERDICT VERIFIED_NO_TILING`.

Lean: unpack the v7.0 asset and then `census_lean_v8.0.tar.gz` at the repository root (about 4 GB of source, much of it
generated certificates), then `cd lean && lake exe cache get` and build each module one at a time, for example
`python3 ../code/lakeserial.py . build Erdos634.Draft.Wk531Final`. Do not run a plain `lake build`. Some modules need
about 9 GB of memory or more; the total time from scratch has not been measured.
