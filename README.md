# The two largest counts of induced even cycles in planar graphs

**[@adamtaheri](https://github.com/adamtaheri)** · Research direction and project coordination

[Manuscript · v4.1.2](paper/SaveryEven.pdf) · [Editable TeX](paper/SaveryEven.tex) · [Lean theorem](proof/PlanarTopTwo.lean) · [Verification instructions](VERIFY.md)

Fix an integer $k \ge 3$. For all sufficiently large $n$ depending on $k$, consider simple planar graphs on $n$ vertices. Count each vertex subset inducing a cycle of length $2k$ once.

Split $n-k$ into $k$ positive parts $p_1 \le \cdots \le p_k$ differing by at most one. Write $B$ for their product and $D$ for the product of the smallest $k-2$ parts.

**The largest count is $B$. The second largest distinct count is $B-D$.** Theorem 1 gives every graph attaining either count.

## Equality cases

A ring has $k$ pairwise nonadjacent hubs in a cyclic order. Each consecutive pair has a nonempty class of vertices whose only hub neighbors are that pair. The classes and hubs exhaust the vertices. Each class induces a disjoint union of paths, allowing isolated vertices. There are no edges between classes.

- **Maximum.** A ring with the balanced sizes in any order.
- **Second value.** In a balanced ring, add exactly one edge joining classes of sizes $p_{k-1}$ and $p_k$ while preserving planarity. Alternatively, use a ring in which the two largest balanced parts $t,t$ are replaced by $t-1,t+1$. The latter option requires $p_{k-1}=p_k=t$.

These descriptions require the existence of a presentation. They do not require it to be unique. The threshold depends on $k$. The theorem makes no assertion for all $n$, odd lengths or lengths growing with $n$.

## Prior work and scope

[Michael Savery](https://arxiv.org/pdf/2108.00526v2#page=4) proposed the balanced construction and [proved the six-cycle maximum and classified all maximizers](https://arxiv.org/pdf/2110.07319v2) in Theorem 3. The maximum and classification here extend to fixed even lengths at least eight. The second value and all its equality cases start at length six.

[Cox and Martin](https://arxiv.org/abs/2101.05911v2) developed the weighted reduction. [Lv, Győri, He, Salia, Tompkins and Zhu](https://arxiv.org/abs/2205.15810v2) obtained the weighted bound and the leading ordinary-cycle asymptotic. The alternating construction gives the corresponding leading induced asymptotic. See also [Győri et al.](https://arxiv.org/abs/2002.04579) on independent blow-ups.

[Lou, Song, Yan and Zhou](https://arxiv.org/pdf/2612.20698v1) proved weighted and planar stability in Lemma 3.7 and Theorem 3.8. Their Theorem 3.8 also supplies the needed planar stability here. The counting argument adapts substantial parts of their Section 4, including the cross-matching obstruction and defect counts. Their exact Theorem 1.2 counts ordinary cycles in triangle-free planar graphs. The present theorem counts induced cycles in simple planar graphs, allowing triangles.

## Formal scope and AI contribution

Lean proves `Even.planarTopTwo` using the exclusion of ordinary $K_5$ and $K_{3,3}$ minors. The equivalence with a crossing-free drawing uses Wagner’s theorem externally. Appendix C explains the correspondence. The discrete stability argument in Appendix B supplies the formal proof. The real-weight argument in Section 2 and Appendix A is a separate written route.

[@adamtaheri](https://github.com/adamtaheri) directed the research and coordinated the project. AI agents developed the mathematical argument, wrote the Lean formalization, drafted the manuscript and carried out computational checks. The [verification record](VERIFY.md) describes the scope of the machine checks. No claim of publication priority or human peer review is made.
