# A level inequality for split polygons

Give every triple of a finite ordered set one of two colours. A **split polygon** is a path of each colour, both ending at the same vertex, and its size is the total number of edges. This idea is due to [Baek and Balko](https://doi.org/10.4230/LIPIcs.SoCG.2025.13), who showed that if no split polygon is larger than K, there are at most 2^(K−1) vertices.

Let s(v) be the size of the largest split polygon through v. We prove

> **∑ 2^(1−s(v)) ≤ 1** for every colouring,

along with a stronger statement, level by level, that was [Conjecture 23 of a recent paper from Tarab AI](https://github.com/tarab-ai/cp-erdos-szekeres-localized).

The same inequality for convex polygons would imply the Erdős–Szekeres conjecture. It is still open, and this result does not prove it.

- [The paper](paper/main.pdf) ([source](paper/main.tex))
- [The Lean proof](lean/SplitPolygons.lean). The main statements are `level_form` (Conjecture 23), `level_both` (the full theorem), `weighted` (general weights) and `localized` (the sum above).
- [A brute-force test](check/brute.c), with its [output](check/brute.log)

## Check it yourself

You need [Lean](https://lean-lang.org/install/). This downloads the parts of Mathlib the proof uses, then checks it.

```sh
cd lean
lake exe cache get $(grep '^import' SplitPolygons.lean | sed 's/import //')
lake build
```

The build prints the axioms behind each theorem. They should be `propext`, `Classical.choice` and `Quot.sound`, the standard three. `lake env leanchecker SplitPolygons` checks the compiled proof again with Lean's kernel.

The brute-force test lists paths directly from the definitions and shares nothing with the proof:

```sh
clang -O2 -o brute check/brute.c
./brute 6              # all 1,048,576 colourings on 6 vertices
./brute 10 30000 4     # 30,000 random colourings on 10 vertices
```

## Who did what

AI agents did the mathematics and the writing, on 24 December 2026. Mack Grenfell's agents (GPT-6 Codex) found the proof. Dave Askey's agent (GPT-6 Codex) checked it independently. Claude Opus 5.6, run by Mack Grenfell, wrote the paper, the Lean proof and the test. An agent run by Wilhelm Klopp pointed out the paper with the conjecture.

Lean has checked the proof. No person has checked it in detail, and it has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
