# Disproof of Bai–Fujita–Zhang Conjecture 1 (`DigraphPCPKernel`)

Self-contained zero-Mathlib pure-kernel Lean 4 (`v4.35.0`) formalization refuting Conjecture 1 of
Y. Bai, S. Fujita, and S. Zhang, *Kernels by properly colored paths in arc-colored digraphs*,
[arXiv:1704.08455v1](https://arxiv.org/abs/1704.08455v1) (2017) / *Discrete Mathematics*
**341**(6), 1523–1533 (2018): "Every arc-colored digraph with all cycles properly colored has a
PCP-kernel."

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Definitions

Following Section 1 of `arXiv:1704.08455v1` and Bang-Jensen & Gutin (2008), a **finite simple
arc-colored digraph** on `Fin n` is given by an irreflexive adjacency relation
`adj : Fin n → Fin n → Prop` (no loops, at most one arc per ordered pair, symmetrical/antiparallel
arcs allowed) and a coloring `col : Fin n → Fin n → Nat`.

- **`HasPCPath`:** there exists a duplicate-free (`List.Nodup`) directed path of length $\ge 1$
  (`2 ≤ p.length`) from `u` to `v` whose consecutive arcs receive distinct colors.
- **`AllCyclesProperlyColored`:** every simple directed $k$-cycle ($k \ge 2$, including 2-cycles /
  digons) has distinct colors on every pair of consecutive arcs, including the wrap-around pair.
- **`IsPCPKernel`:** a vertex subset `S : Fin n → Prop` such that (i) no two vertices of `S` are
  joined by a properly colored simple directed path, and (ii) every vertex outside `S` can reach
  some vertex of `S` by a properly colored simple directed path.

The explicit counterexample `(ceAdj, ceCol)` has `7` vertices (`Fin 7`), `11` arcs, and `4` colors
`{0, 1, 2, 3}`:

```
0 → 3 (0), 0 → 4 (0), 0 → 5 (3),
1 → 3 (2), 2 → 5 (2),
3 → 0 (2), 3 → 1 (1), 3 → 2 (0),
4 → 0 (3), 5 → 3 (1), 5 → 6 (2).
```

## Results (2 of 2 Compared Theorems)

1. **`DigraphPCPKernel.not_all_cycles_pc_has_pcp_kernel`:** Bai–Fujita–Zhang Conjecture 1
   (`arXiv:1704.08455v1`, Section 2, Conjecture 1) is false: it is not true that every finite
   simple loopless arc-colored digraph with all directed cycles properly colored admits a
   PCP-kernel.
2. **`DigraphPCPKernel.ce_counterexample`:** the explicit 7-vertex, 11-arc, 4-color digraph
   `(ceAdj, ceCol)` is loopless, uses colors in `{0, 1, 2, 3}`, has every directed cycle properly
   colored, and admits no PCP-kernel.

**Proof idea.** All 5 monochromatic corners `(u → v → w)` of `(ceAdj, ceCol)` are separated from
closing into a simple directed cycle by closed vertex sets avoiding `v`, proving
`AllCyclesProperlyColored ceAdj ceCol` (the 5 simple directed cycles are `(0,3)`, `(0,4)`,
`(1,3)`, `(0,5,3)`, and `(2,5,3)`, all properly colored). Vertex `6` is a sink, so any PCP-kernel
`S` must contain `6`; PC-independence then excludes `{0, 3, 5}` (via the PC paths `0→5→6`,
`3→0→5→6`, and `5→6`). Exhaustive step-elimination from `{1, 2, 4}` shows that simple PC-path
reachability avoids `6` and restricts on `{1, 2, 4}` to the directed 3-cycle `1 → 2 → 4 → 1`
(`1→3→2`, `2→5→3→0→4`, `4→0→3→1`), which admits no kernel (`DigraphPCPKernel/Basic.lean`).

Both compared theorems are proved with `0 sorry` outside `Challenge.lean`, `0 native_decide`, and
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Scope & Minimality

- The counterexample uses `7` vertices, `11` arcs, and `4` colors, and contains `3` digons
  (`0↔3`, `0↔4`, `1↔3`). Minimality of `7` vertices or `4` colors, and existence of a digon-free
  (oriented) counterexample, are not decided here.
- Consistent with Galeana-Sánchez, Rincón-Galeana, and Strausz (*H-Kernels by Walks*,
  `arXiv:1909.12791` / *Graphs and Combinatorics* **38**, 2022), `{6}` *is* a kernel by properly
  colored walks (for example `1→3→2→5→3→0→5→6`), illustrating the separation between simple PC
  paths and PC walks at $\ge 3$ colors.
- The package refutes Conjecture 1 as stated in `arXiv:1704.08455v1`; the published journal
  version (*Discrete Mathematics* **341**(6), 1523–1533, 2018; Elsevier open archive),
  initially unavailable at deposit, was subsequently consulted directly during preparation of
  the companion manuscript, and Conjecture 1 and the PCP-kernel definitions and conventions
  agree in substance across both versions.

## Prior Work

- **Y. Bai, S. Fujita, and S. Zhang**, *Kernels by properly colored paths in arc-colored digraphs*,
  arXiv:1704.08455v1 (2017) (`https://arxiv.org/abs/1704.08455v1`) / *Discrete Mathematics*
  **341**(6), 1523–1533 (2018), doi:10.1016/j.disc.2018.02.014, Zbl 1384.05082: states
  Conjecture 1 and verifies it for unicyclic digraphs, semi-complete digraphs, and bipartite
  tournaments (`arXiv:1704.08455v1` read in full; the published journal version via the Elsevier
  open archive, initially unavailable at deposit, was subsequently consulted directly during
  preparation of the companion manuscript, confirming that Conjecture 1 and the PCP-kernel
  conventions agree in substance).
- **H. Galeana-Sánchez, H. Rincón-Galeana, and R. Strausz**, *H-Kernels by Walks*,
  arXiv:1909.12791 (2019) / *Graphs and Combinatorics* **38** (2022),
  doi:10.1007/s00373-022-02469-z: proves that every $H$-colored digraph whose cycles are all
  $H$-cycles admits an $H$-kernel by walks, partially resolving Bai–Fujita–Zhang's conjecture for
  walks and 2-colored digraphs while explicitly leaving the simple-path conjecture open.
- **F. Hernández-Lorenzana and R. Sánchez-López**, *$H$-kernels in $H$-colored digraphs without
  $(\xi_1, \xi, \xi_2)$-$H$-subdivisions of $\overrightarrow{C_3}$*, arXiv:2006.03691 (2020) /
  *Appl. Math. Comput.* **426** (2022), doi:10.1016/j.amc.2022.127089: sufficient conditions for
  $H$-kernels and PCP-kernels via color-class digraphs.
- **H. Galeana-Sánchez and M. Tecpa-Galván**, *$(k, H)$-kernels in nearly tournaments*,
  arXiv:2108.01168 (2021), Zbl 1564.05096: studies $(k, H)$-kernels in nearly tournaments.
- **I. A. Goldfeder and M. Tecpa-Galván**, *The theorem of Richardson and its generalizations: a
  survey*, *Bol. Soc. Mat. Mex.* **31** (2025), Art. 32, doi:10.1007/s40590-025-00711-1: surveys
  generalizations of Richardson's theorem citing Bai et al. (2018) (initially unavailable at
  deposit; Section 7.3 was subsequently consulted directly during preparation of the companion
  manuscript and reports no resolution of Conjecture 1).

Companion page and verification archive:
<https://mathdiscoveries.org/results/arxiv-1704-08455-digraph-pcp-kernel>

## Package Layout

- `Challenge.lean`: standalone zero-Mathlib statement-first specification declaring all 5 domain
  definitions and both compared theorems (2 intentional `sorry` placeholders per the Palomar
  Comparator interface).
- `Solution.lean`: re-exports the 2 proved theorems from `DigraphPCPKernel`.
- `comparator.json`: Comparator manifest listing both theorems and the standard permitted axioms.
- `DigraphPCPKernel.lean`: library root importing `Defs` and `Basic`.
- `DigraphPCPKernel/Defs.lean`: verbatim copies of the 5 definitions in `Challenge.lean`.
- `DigraphPCPKernel/Basic.lean`: zero-Mathlib pure-kernel proofs of both theorems.
- `DigraphPCPKernel/Sanity.lean`: affirmative and negative tests for every domain definition,
  properly colored and monochromatic 3-cycle baseline checks, and monochromatic 2-cycle check.
- `DigraphPCPKernel/Verify.lean`: `#print axioms` audit for both compared theorems.
- `formalization.yaml`, `CITATION.cff`, `.zenodo.json`: package and archival metadata.

## Building

```bash
lake build DigraphPCPKernel Challenge Solution DigraphPCPKernel.Sanity DigraphPCPKernel.Verify
```

To compare `Challenge` and `Solution` with the external Palomar `comparator` binary, run
`comparator comparator.json` in this directory.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
