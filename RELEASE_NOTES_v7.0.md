# Release v7.0 (8 December 2026): the tile counts up to 400, in Lean

All versions (concept DOI): doi:10.5281/zenodo.23400433.

A positive integer N is a *tile count* if some triangle can be cut into N pairwise congruent triangles (Erdős Problem
634). **The problem is not solved here.** This release adds one Lean theorem: for every N with 1 ≤ N ≤ 400 it says
whether N is a tile count.

**Every check described below was made inside the project, by the author and AI assistants. No person outside the
project has read the statement, the proofs or the certificates.**

## The statement

`Erdos634.Draft.Wk101.tileCount_iff_le_400` (`lean/Erdos634/Draft/Wk101Upto400.lean`):

```lean
theorem tileCount_iff_le_400 (N : ℕ) (h1 : 1 ≤ N) (h400 : N ≤ 400) :
    TileCount N ↔ N ∈ Erdos634.Draft.Wk96.tileCounts400
```

There is no other hypothesis. The notions used:

```lean
def TileCount (N : ℕ) : Prop := Nonempty (CongruentDissection N)

structure Tri where
  pts : Fin 3 → Plane
  indep : AffineIndependent ℝ pts
structure Dissection (N : ℕ) where
  target : Tri
  tile : Fin N → Tri
  covers : (⋃ i, (tile i).carrier) = target.carrier
  interiors_disjoint :
    Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier)
def Tri.Congruent (T U : Tri) : Prop :=
  ∃ (f : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3)), ∀ k, f (T.pts k) = U.pts (σ k)
structure CongruentDissection (N : ℕ) extends Dissection N where
  model : Tri
  tiles_congruent : ∀ i, (tile i).Congruent model
```

(`carrier` is the convex hull of the three vertices.) The target and the tile are arbitrary, reflections are allowed,
and no edge-to-edge or lattice condition is imposed.

## The list (197 values; the other 203 values in 1..400 are not tile counts)

1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 16, 17, 18, 20, 24, 25, 26, 27, 28, 29, 32, 34, 36, 37, 40, 41, 44, 45, 48, 49, 50,
52, 53, 54, 58, 61, 63, 64, 65, 68, 72, 73, 74, 75, 77, 80, 81, 82, 84, 85, 88, 89, 90, 96, 97, 98, 99, 100, 101, 104,
106, 108, 109, 112, 113, 116, 117, 121, 122, 125, 126, 128, 130, 136, 137, 143, 144, 145, 146, 147, 148, 149, 150, 153,
157, 160, 162, 164, 169, 170, 173, 175, 176, 178, 180, 181, 185, 189, 192, 193, 194, 196, 197, 200, 202, 205, 207, 208,
212, 216, 218, 221, 224, 225, 226, 229, 232, 233, 234, 240, 241, 242, 243, 244, 245, 250, 252, 256, 257, 260, 261, 264,
265, 269, 272, 274, 275, 277, 280, 281, 288, 289, 290, 292, 293, 294, 296, 297, 298, 300, 305, 306, 308, 312, 313, 314,
317, 320, 322, 324, 325, 328, 330, 333, 336, 337, 338, 340, 343, 345, 346, 349, 350, 352, 353, 356, 360, 361, 362, 363,
365, 368, 369, 370, 373, 375, 377, 384, 386, 388, 389, 392, 394, 396, 397, 400

164 of them are classical (squares, sums of two positive squares, 3k², 6k²). The other 33 are
28, 44, 63, 77, 84, 88, 99, 112, 126, 143, 175, 176, 189, 207, 224, 240, 252, 264, 275, 280, 297, 308, 312, 322, 330,
336, 343, 345, 350, 352, 368, 375, 396.

## What is checked, and how

**Lean kernel.** The theorem and everything it imports were accepted by Lean 4.30.0 (Mathlib v4.30.0). The recorded
axioms are `propext`, `Classical.choice`, `Quot.sound`. The import closure is 5,995 project modules (about 1.58 GB of
source); a comment-aware scan finds no `sorry`, `native_decide`, `Lean.ofReduceBool` or `axiom` declaration. The
exclusions that rest on computer searches (for example 135, 329, 332, 351, 385) are certificates replayed by the kernel
through checkers with proved soundness theorems. No search program or SAT solver is trusted.

**Build status.** The theorem was built in the author's working repository on 29 November 2026. On 8 December 2026 all
5,995 sources were found byte-identical to those recorded in the build traces, all build products matched their traces,
and no import was stale. **It has NOT been rebuilt on this public tree** and not rebuilt from scratch, and no second
kernel (such as lean4checker) has replayed it. The files shared with the earlier releases differ from the files that
were built only in comments (checked for all 1,614 of them that differ), and 109 files in the attached archive also have
edited comments (internal paths and notes removed) relative to the files that were built.

**Internal audits** (AI sessions that had not written the files; not an outside check). Read: the statement and the
definitions above; the list; the statement for N ≤ 300; the exclusions of 329, 332, 351 and 385 with their reductions
and the checker soundness; the statements of the per-value lemmas for 301..400. Verdict in each: the statement matches,
with notes on reproducibility. The primes N ≡ 3 (mod 4) use `theoremP_6`, audited internally only.

**Not audited.** The internal proofs of most modules, including newer generic constructions and chain lemmas and the
generated data modules, were not read; they rest on the kernel. A few hundred modules of the closure still carry the word
"unaudited" in their comments. There is no complete list of the declarations the theorem depends on (producing it
exceeded the memory limit).

## Priority and what was public before

We claim only that we know of no earlier public statement, in Lean or otherwise, deciding every N ≤ 400. We have not
searched exhaustively, and many of the individual values were published by others first.

* **N ≤ 200:** decided in our v1.0 (15 October 2026, Lean). D. Paliy had announced the exclusions of 60, 105, 135 and
  154 earlier.
* **N ≤ 283:** D. Paliy published a computer-assisted classification of every N ≤ 283 on 19 November 2026
  (`DenisUkranian/erdos-634-tilings`: 141 positive, 142 negative, "next undecided count is 284"), including the
  exclusions of 231 and 236 and the 280-tiling. Our lists agree with those counts. Our Lean proofs of these values
  came later. Paliy also published an exclusion for 329 (research note of 19 November 2026). The 280-tiling used here is Paliy's.
* **N = 236, 332:** `nil-commits/erdos634-n236` and `erdos634-n332` published computer-certified refutations (not
  Lean) of the cases T₂(4,5) and T₂(5,6) on 25 November 2026, before our Lean proof of 332.
* **N = 284 and N ≤ 300:** `maddog107/erdos-634-n284` published on 8 December 2026 a computer-assisted exclusion of 284
  and a census of N ≤ 300 (conditional on cited classification results). Its lists agree with ours. Our Lean proof of
  284 dates from 28 November 2026 and was not public.
* **Primes:** D. Paliy first (29 September 2026); Beeson–Roșu; independently ours.
* **88, 189:** J. P. Harries published tilings first; ours are different certificates.
* **351, 385:** we found no earlier public claim in the sources above.

What is new compared with our v6.0: v6.0 states that every N ≤ 200 is decided; this release states it, in Lean, for
every N ≤ 400.

## Credits

* **M. Laczkovich:** classification of the pairs (triangle, tile); junction lemmas.
* **D. Paliy:** first public proof of the prime case; many of these values announced first; constructions (including the
  280-tiling, the F3 layouts and the 375 family) and reduction notes used as chain inputs.
* **M. Beeson** and **M. Beeson with G. Roșu:** tiling theory, methods and constructions.
* **M. Beeson with Y. X. Zhang:** rationality of triangle tilings. **Y. X. Zhang:** the 2π/3 families.
* **B. Herdt:** the 1125-tiling and macro-dissection layouts.
* **A. Soifer; S. L. Snover** (with C. Waiveris and J. K. Williams): the classical constructions and rep-tilings.
* **J. P. Harries:** tilings and status list.
* **CaDiCaL:** A. Biere and coauthors. **IPASIR-UP:** K. Fazekas and coauthors. Used to find certificates; not trusted.

The work was carried out with the assistance of Claude (Anthropic), under the author's direction.

## How to check

Unpack the attached `le400_lean_v7.0.tar.gz` at the root of this repository at tag v7.0 (3,118 files, about 1 GB). Then:

```
cd lean
lake exe cache get
python3 ../code/lakeserial.py . build Erdos634.Draft.Wk101Upto400
lake env lean axioms/AxiomsLe400.lean
```

`lakeserial.py` builds one module at a time. Do not run a plain `lake build`: it compiles many large certificate modules in parallel and can exhaust memory. Elaborating the final file alone took about 9 GB. The total build time from scratch has not been measured.

The five clausal certificates behind 332 and 351 are not shipped as certificate files; their
content is in the generated Lean modules, which is what the kernel checks.
