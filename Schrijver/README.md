# Schrijver's Conjecture B in Lean 4

**Main result.** Lean proves the product inequality for every finite simple graph with even degrees, and proves the complete equality criterion. There is no bound on the degrees, order or number of components. The theorem `Schrijver.conjectureB` has type `Schrijver.ConjectureB`. The theorem `Schrijver.schrijver` states both assertions directly in terms of mathlib's `SimpleGraph.degree`.

This project accompanies the English research draft *Eulerian orientations and Schrijver's conjecture*. The draft and formalization were co-developed with OpenAI Codex. The results below refer to this source tree. They carry no claim of external review.

## What the code counts

In `Schrijver/Model.lean`, the out-neighbours of each vertex form a finite set. `Directs.cover` and `Directs.disjoint` impose exactly one direction on each edge, and forbid any direction on a non-edge. `Balanced` says that twice the number of out-neighbours equals the degree. The cardinality `epsilon G` counts these assignments on the given vertices. `deg_eq_degree` identifies the degree with the mathlib definition.

There is also a second definition, `arcCount G`. It filters all finite sets of ordered vertex pairs by edge support, the exclusive choice of a direction for each edge, and equality of the incoming and outgoing arc counts at every vertex. `arcCount_eq` gives a bijection with the out-neighbour representation. `schrijver_arcs` uses this count, complete graphs on `Fin (G.degree i + 1)`, and the original graph's reachability and adjacency.

Writing ε for this count, the theorem is

    ε(G) ≤ ∏ᵢ ε(K_{dᵢ+1})^{1/(dᵢ+1)}.

Equality holds exactly when every pair of distinct vertices in the same connected component is adjacent. This includes isolated vertices and the empty graph. The inequality uses real powers of positive integers.

## Where to start

All names below are relative to the namespace `Schrijver`. Open `Schrijver.lean` for the import list and axiom audit. All other modules are under `Schrijver/`.

| Entry point | Meaning |
| --- | --- |
| `schrijver` in `ConjectureB.lean` | Full inequality and equality criterion using mathlib's graph degree |
| `sharp_all`, `conjectureB`, `equality_all` | Combined and separate statements for every even-degree input |
| `schrijver_arcs` in `SchrijverArcs.lean` | Full result using indegree and outdegree counted directly on a set of arcs |
| `strict_narrow` | Strict inequality in the last remaining family of connected graphs |
| `sharp18` in `Eighteen.lean` | A separate proof through degree eighteen |
| `Loop.formula`, `Loop.deletion`, `Loop.Special.integral` | Pairings, deletion and the refined one-full-neighbour estimate |
| `Angle.log_bound`, `Open.vertex`, `Scalar.tests`, `Scalar.all_endpoints` | Analytic estimates for the local steps, including the tests (12)–(14) in the ranges needed for those steps |
| `Loop.Residual.twins`, `Loop.Residual.twenty` | Shape and degree restrictions on a failure of descent |
| `Triangle.Missing.exact_count`, `Triangle.Missing.bound` | Exact count after deleting a triangle from a complete graph, and a strict comparison |
| `Loop.TwinSet.partial_gain`, `Scalar.four_term` | Gain for deleting any nonempty subset of a twin clique, and the four-deletion estimate through degree twelve |
| `Loop.TwinSet.precise`, `Scalar.prices14`, `Loop.TwinSet.fourteen` | The sharpened telescoping estimate and the remaining cases in degree fourteen |
| `Rows.spread_ge`, `Transfer.Board.extremal`, `Transfer.core_bound` | Pairwise transfers and the two score comparisons in (17), with the resulting counting bound |
| `Loop.TwinSet.ratio_bound`, `Loop.TwinSet.thin_move` | A direct block comparison for three or four common neighbours, conditional on price order |
| `Loop.TwinSet.stronger_precise`, `Scalar.d18k5`, `Loop.TwinSet.deg18` | The gain from (53)–(54) and the boundary case at degree eighteen |
| `Port.reciprocity`, `Loop.state_identity` | A parity identity for two pairings and the exact count of active states with labelled free ends |
| `regular_noncomplete`, `sparse_upper` | Unconditional strict bounds using the explicit function `Scalar.bar` under the stated graph hypotheses, with no upper limit on the degree |
| `sharp_regular_of_lower`, `sharp_sparse` | Sharp results under the displayed lower bound on complete-graph counts |
| `Loop.original_pair`, `Loop.TwinSet.original_move` | The two-deletion comparison using 0.61 and 0.35, with scaled gain greater than 1/20 starting at degree eighteen |
| `Network.Paired.red_sum`, `Network.Paired.blue_sum`, `Network.reach` | The counting recurrences (55) and the two prices for a join |
| `Subdivision.BlockEnd.completed`, `Exterior.Block.local_upper` | Suppression of subdivision vertices and the local bound for each completion |
| `Cutset.pair_compl`, `Cutset.loop_sum` | Complement symmetry and average loop counts |
| `Closure.local_half`, `Closure.network_CS`, `Closure.closed_bound` | The local injection, Cauchy–Schwarz for pairs, and the exact closure bound (23) |
| `Exterior.Data.limit`, `Cutset.exterior_move` | The exterior estimate with bound 21/40 and strict descent whenever the block meets the exterior |
| `Loop.closed_only`, `Loop.proper_upper`, `far_upper` | The shape of every remaining case, the proper active set bound, and (56) |
| `Circular.fourier`, `Circular.signed_formula` | The real trigonometric integral for the orientation probability |
| `Circular.center_formula`, `Circular.J_upper` | The center coordinate and the Gaussian upper bound |
| `Circular.sign_tangent`, `Circular.integral_lower`, `Circular.J_lower` | Polynomial minorant, integration, and the lower estimate on a short arc |
| `Circular.triangle_bound`, `Circular.outside_clique` | Bounding the contribution outside a short arc |
| `regular_tournament_bound`, `prices_decrease` | All even degrees in the regular tournament estimate, and strict decrease for d ≥ 20 |
| `sharp_regular`, `sharp_even_order`, `sharp_no_universal`, `sharp_outside` | Unconditional results in unbounded degree, including equality |
| `only_narrow` | Reduction to one comparison on nearly complete graphs |
| `Marginal.one_coordinate`, `Marginal.Family.marginal_concave` | A level-set argument and a proof of log-concavity under marginalization over the box |
| `Marginal.normal_integral`, `Marginal.cosine_compare` | The truncated Gaussian comparison on one half-period |
| `Circular.fill_integral`, `Circular.edge_control` | The exact one-edge lower bound and an explicit quadratic-form estimate |
| `Circular.J_confined`, `Circular.compare_log` | Accumulated edge charges and the margin in the true product of tournament probabilities |
| `Circular.Sparse.outer_sum`, `Circular.two_rates`, `Circular.total_outside` | Summed triangle cost, two steps of the recurrence and the bound for all residual graphs |
| `Circular.strict_of_outer` | Recombination into the original strict inequality |

## How the finite part works

The argument proceeds by deletion, keeping the original capacity of each surviving vertex. A full vertex has all of its neighbours still present. A strict descent argument handles open vertices, separated maxima, and maximum cliques with unequal rows. At a residual clique all vertices have the same outside neighbourhood. Three such neighbours force a complete graph with the edges of one triangle missing. Four or more are handled through degree twelve by deleting four vertices of the clique and telescoping the potential. This last test has strict margin greater than 1/500. The argument applies uniformly over all graph orders.

At degree fourteen the first deletion also accounts for the entire difference between the true and auxiliary prices on the full neighbourhood. If the common row has four vertices, deleting all eleven vertices in the clique gives margin greater than 1/1000. With five or more common neighbours, deleting four vertices gives margin greater than 1/200.

For degrees sixteen and eighteen a switch of a marked incidence proves both comparisons in (17). Conditioning on the directions outside the core gives a direct argument for three or four common neighbours. This part works in every degree under the price inequality displayed in `Loop.TwinSet.thin_move`. With five or more common neighbours at degree sixteen, seven deletions suffice. In degree eighteen use seven deletions with six or more common neighbours, and fourteen deletions with five. At the second deletion the derivative is at least 3/4 over the relevant interval. The extra term is one quarter of the coefficient in (53). Even in the last case, the margin is strictly greater than 1/5000.

The nine counts at orders 3 through 19 are derived from the score recurrence in `Rows.lean` and checked by the Lean kernel using `GroupedRows.lean`, `Certify.lean` and the five `Fast19` modules. The proof derives the recurrence from labelled orientations, proves invariance under permutations, checks each row against the preceding layer, and starts from the empty tournament. Equal remaining scores are grouped with binomial multiplicities. Every search result is checked against the full list. The paper gives a separate hand evaluation for the six orders through thirteen. The certificate data and rational endpoints are checked inside Lean.

## Scope beyond degree eighteen

For even d, `Loop.Enough d` is the inequality

    Scalar.bar d ≤ log(ε(K_{d+1}) / 2^{d(d+1)/2}) / (d+1).

The left side is defined by the right side for d ≤ 12. For d > 12, putting m = d+1 and c = log(π/2)/2, it is

    (log m + c − 1/2)/m + 1/(8m²) − c − (log m)/2.

The comparison is proved for every even d. Degrees fourteen, sixteen and eighteen use the exact counts in Section 18. For m ≥ 21 the proof in Lean uses half-angles in (−π/2, π/2), fixes one angle at zero and separates the global center by translation and a one-dimensional Gaussian integral. Write Gₘ = exp((1−m/2) log m − (m−1)c). On a common short arc the integral J satisfies

    Gₘ exp(−1/2 + 1/(8m) + 4/(5m²)) ≤ J ≤ Gₘ.

For the lower estimate, average over coordinate signs under a product weight proportional to cos(x)^(m+1). A polynomial in sine and tangent moments bounds the exponential tangent from below. A single large tangent pair makes the tangent nonpositive, so its contribution requires no probability estimate. On the complement of a short arc the triangle argument gives an absolute error at most 3Gₘ/(100m²). These bounds suffice for the signed integral. The proof does not require a multivariate change of variables. The price comparison also uses the separate one-vertex deletion in `Loop.clique_upper`.

For a connected graph the final case has order n = d + 1 for even d ≥ 20 and has at least one universal vertex. Write eᵢ = d − dᵢ. At least five eᵢ are positive, 10 ≤ Σᵢ eᵢ ≤ 2d/3 and 9eᵢ ≤ 2d for each i. These conditions define `Loop.NarrowCase` in the presence of the stated graph hypotheses. The theorem `only_narrow` uses a strict comparison in this family as its sole extra hypothesis. It does not introduce that comparison as an axiom. The proof by components accounts for disconnected graphs.

The argument for the Section 7 estimate uses finite sums. Boundary colours give a partition function that depends only on the numbers of occupied positions in each exterior row. The two averages in (22) and (23) are kept separate. The first reassigns the inner labels on fixed positions. The second counts selections of positions, allowing different rows to be correlated through matched pairs. The proof of `Closure.closed_bound` is valid for arbitrary finite matchings and row assignments. The factor 17/24 is used only after the exact estimate with √(1/2) has been proved.

## The last comparison

Fix a universal vertex and write J for the pinned integral restricted to pairwise distances less than π/2. In a graph with all missing edges supported on a set of k vertices put l = n − k and Dᵢ = n − eᵢ. For a missing pair ij, any positive r with

    (xᵢ − xⱼ)² ≤ r Σ_{uv∈E} (xᵤ − xᵥ)²     for every real x

gives J(H + ij) ≥ exp(−r/2) J(H). The adjusted density is log-concave. The formal proof takes one marginal at a time using lengths of superlevel sets and the layer-cake identity, then integrates a Gaussian cosine identity on a finite interval. Completing the square gives the admissible r

    Σ_{v∈{i,j}} [1/Dᵥ + (1+eᵥ/l)/Dᵥ²].

Adding missing edges and telescoping gives J(H) ≤ exp(B) J(Kₙ) where B is the sum over all vertices of

    ½ log(n/Dᵢ) + (¾ + eᵢ/(2l))(1 + 1/Dᵢ)(1/Dᵢ − 1/n).

On the residual family the normalized target has logarithm at least log p(Kₙ) + B + 27/(10n²). The absolute integral is at most J(H) + 31Gₙ/(20n²). The second bound follows by two triangle deletions, with an improved estimate when both other vertices are universal. The remaining integral is bounded by retaining a clique of universal vertices. The errors fit inside the margin since p(Kₙ) ≥ 3Gₙ/5, the clique error is at most 3Gₙ/(100n²), and B ≥ 0. The resulting strict comparison completes the proof by components.

The formal statements concern Theorem 1 of the accompanying draft, including the equality case. The argument in the angular sections uses several independent estimates. The free-end and weighted versions in the paper are separate mathematical statements. No claim of a complete Lean proof of those statements is made here.

The full research bundle also contains two separate Lean files. `Schrijver_Hand_Bounds.lean` proves the same arc statement using the revised estimates in Sections 6, 7, 8 and 12. Its scaled gain for the indicated pair of deletions exceeds 1/16. It uses 1/2 in (25), a quarter per unit of scaled deficit in Section 8 and the bound 4Gₙ/(3n²) in (31). `Schrijver_Cosine_Moment.lean` verifies the second moment and its comparison with the explicit error term in Section 11. Neither file is required for this main project or included in its module counts.

## Reproduction

Use Lean 4.33.1 with the pinned mathlib revision in `lake-manifest.json`. With elan on the path, run these commands from the extracted directory containing `lakefile.toml`. Initial dependency retrieval requires network access unless the matching packages are already present.

```sh
lake exe cache get
lake build Schrijver
lake env lean Schrijver.lean
lake env leanchecker -v Schrijver
lake env leanchecker --fresh -v Schrijver
```

The recorded build used matching cached dependencies on Linux. The archive contains 450 Lean modules including the root. `modules.txt` lists the exact local dependency closure. The 448 statements audited by `#print axioms` use only `propext`, `Classical.choice`, and `Quot.sound`. The source uses neither proof placeholders nor native decision procedures. Kernel evaluation with `decide +kernel` checks the finite arithmetic.

Both project replay and fresh replay finished. The ordinary checker replays each project module against its imports. The fresh checker replays the root and the constants of its imports from an empty environment. Both checks use Lean’s kernel. See `logs/` for the build, toolchain, axiom and replay records. Run `sha256sum -c SHA256SUMS` from the project directory to check the archived bytes. Build products and third-party dependencies are excluded.
