# Scope and verification

## The historical question

* [University of Wrocław archive](https://wmi.uwr.edu.pl/biblioteka-wydzialowa/nowa-ksiega-szkocka/) and [volume I, manuscript page 4](https://wmi.uwr.edu.pl/wp-content/uploads/sites/288/2022/11/ksiega_szkocka_1.pdf#page=5). The relevant entry is the second of Choquet's two questions on 6 July 1946, circled number 4.
* [Selected Problems in R. D. Mauldin, ed., The Scottish Book, 2nd ed.](https://doi.org/10.1007/978-3-319-22897-6_9), p. 299, reproduces the question in English. Problem numbering here refers to the **New** Scottish Book.

We use the small inductive dimension for Menger dimension. For compact metric spaces the usual inductive and covering dimensions coincide. Choquet's boundary is taken in the original metric space. An open set in a cover may have many components.

A search on 19 December 2026 using the problem number, author, book title in several languages, boundary diameters, Menger dimension and snowflaked intervals found no earlier explicit resolution. The GitHub survey included branch tips of MathNotSlop, Functor Foundation's Scottish Book repository, We-Solve/research and other public collections. The search was selective. Unindexed texts, different terminology and unpublished solutions may escape it. The interval argument is elementary and may well be known. The historical sources establish the question and date. Its continued open status and priority remain unverified.

## Kernel check

The file [Choquet4.lean](Choquet4.lean) uses Lean 4.35.0-rc2 and [Mathlib at 0653561](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55). It was compiled in an isolated directory against prebuilt dependencies, imported by a second Lean file, and replayed by both `leanchecker --verbose Choquet4` and `leanchecker --fresh Choquet4`. The [Lake instructions](README.md#verification) give a way to reproduce the build.

* Source SHA-256 is `312a8f4cf032c736b33fbd7c851f27df62bef75fd8876d732faabd43d16fd4a0`.
* `#print axioms Choquet4.counterexample` reports `propext`, `Classical.choice` and `Quot.sound`.
* `Choquet4.dimI` proves the dimension of the closed unit interval. The proof transfers compactness and dimension along the snowflaking homeomorphism.
* `Choquet4.cover_bound` applies to any family indexed by `Fin n` satisfying openness, coverage and the strict mesh condition. Each boundary hull has Lebesgue length bounded by its squared boundary diameter. Subadditivity gives the desired lower bound.
* `Choquet4.Vanishes` requires covers of arbitrarily low cost for **each** positive mesh. This is equivalent to vanishing of the limit since the nonnegative infima increase as the mesh decreases. At mesh $1/2$ the cost is at least $1/2$. This proves `Choquet4.counterexample` without taking a formal limit.

## Arguments in the paper

The sharp limiting value also uses the elementary interval upper bound on page 1. The remaining results are mathematical arguments awaiting independent review.

1. The chart decomposition used on page 2 is due to [Kirchheim](https://doi.org/10.1090/S0002-9939-1994-1189747-7), in the form of [Bate and Takač, Lemma 2.6](https://wrap.warwick.ac.uk/id/eprint/182796/7/WRAP-Typical-Lipschitz-images-rectifiable-metric-spaces-2024.pdf#page=11). Bounded turning is used to join consecutive points in the ambient space. A single Lipschitz extension and its negative allow comparison of two boundary values for opposite directions.
2. The carpet belongs to the family studied by [Mackay, Tyson and Wildrick](https://arxiv.org/abs/1201.3548). The paper includes the needed metric and regularity estimates and computes the cost in the intrinsic metric.
3. For real trees the projection is locally constant away from a finite subtree. This keeps the boundary of a pulled-back open set on the finite subtree. A diameter estimate on the full inverse image alone would give no such control.
4. The two examples are joined at a point. The measure calculation first restricts to sets bounded away from that point, then uses countable additivity and zero measure of the point. Regularity constants are independent of the relative scales.
