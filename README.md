# Boundary diameters and Hausdorff measure

**Letian Cheng** · Research draft · 19 December 2026

[Six-page paper](paper.pdf) · [Lean proof](Choquet4.lean) · [Scope and checks](NOTES.md) · [LaTeX source](paper.tex)

## Choquet's problem

On 6 July 1946 Gustave Choquet entered [Problem 4 of the New Scottish Book](https://wmi.uwr.edu.pl/wp-content/uploads/sites/288/2022/11/ksiega_szkocka_1.pdf#page=5). Cover a compact metric space by finitely many open sets of diameter less than $\varepsilon$. For each set, square the diameter of its boundary. Does the infimum of the sum tend to zero as $\varepsilon$ tends to zero whenever the space has Menger dimension one?

**The answer is negative.** Give $[0,1]$ the distance $d(x,y)=\sqrt{|x-y|}$. The topology is unchanged. For any such cover, the ordinary interval hulls of the relative boundaries cover $[\varepsilon^2,1-\varepsilon^2]$. Their lengths are exactly the squared boundary diameters in this metric. For $0<\varepsilon<1/2$ this gives

$$
1-2\varepsilon^2 \le A(\varepsilon) \le 1.
$$

The limiting cost is one. The lower bound applies to disconnected cover members as well.

## Further results in the paper

* **Theorem 2.** For compact metric spaces of bounded turning, the measure obtained from countable fine open covers with cost $\operatorname{diam}(\partial U)^n$ equals unnormalised Hausdorff measure on countably $n$-rectifiable Borel sets, for integer $n\ge 1$.
* **Theorem 3.** Among compact geodesic Ahlfors 2-regular spaces of topological dimension one, the ratio of Choquet's cost to unnormalised two-dimensional Hausdorff measure takes every value in $[0,1]$. A carpet and a real tree give the two endpoints.

## Verification

`Choquet4.counterexample` formalises the negative answer, including compactness, small inductive dimension one and the quantitative lower bound. The matching upper bound and Theorems 2 and 3 are proved in the paper only. The draft awaits independent review. No priority claim is made.

With the pinned Lean toolchain and Mathlib revision, the commands to build and replay the formalisation are

```sh
lake update
lake exe cache get
lake build Choquet4
lake env leanchecker --fresh Choquet4
```

See [the verification record](NOTES.md#kernel-check) for the local run. To typeset the paper, run `python build_pdf.py` with pdfLaTeX, TikZ, TeX Gyre Termes, pypdf and ReportLab installed.
