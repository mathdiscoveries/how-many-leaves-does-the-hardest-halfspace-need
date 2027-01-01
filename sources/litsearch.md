# Search log

Searches of December 31, 2026, and the works found. "The claim" is the size law of `target.md`.

- The proof uses the vertex-isoperimetric theorem of Harper for the cube. Section 2 of `proof.md` proves the version
  that it needs, and names https://arxiv.org/abs/1806.11061 for the statement.
- The works in the table of candidates were judged from their abstracts. The full text of C1, "On the decision tree
  complexity of threshold functions", could not be opened.

## Restatements

### Restatement A (Optimal stopping / Sequential analysis of simple symmetric random walks)
Let $X_1, \dots, X_d$ be i.i.d. $\mathrm{Bernoulli}(1/2)$ random variables with partial sums $S_j = \sum_{i=1}^j X_i$. An ordered deterministic decision tree corresponds to a stopping time $\tau \in \{0, \dots, d\}$ adapted to $\mathcal{F}_j = \sigma(X_1, \dots, X_j)$, whose leaf count is the exponential moment $\mathbb{E}[2^\tau]$. For the terminal majority event $V_d = \mathbf{1}\{S_d \ge \lceil d/2 \rceil\}$, the minimum Bayes risk at stopping is $\mathbb{E}[\min(q_\tau, 1-q_\tau)]$ where $q_\tau = \Pr[V_d = 1 \mid \tau, S_\tau]$. The claim states that $\min\{\mathbb{E}[2^\tau] : \mathbb{E}[\min(q_\tau, 1-q_\tau)] \le \varepsilon\} = \Theta(2^{td}/\sqrt{1+td})$ uniformly for all $d \ge 1$ and $\varepsilon \in [0,1/2)$, where $t = \cos^2(\pi\varepsilon)$ is governed by the discrete arcsine law $C_m(i) = \sum_{0 \le j < i} u_j u_{m-j}$, and that any weighted sum event $\mathbf{1}\{\sum w_i X_i \ge \theta\}$ (or regular monotone event) achieves at most a constant factor larger minimum $\mathbb{E}[2^\tau]$ (with ratio $\to 1$ for odd $d$ as $td \to \infty$). (Search lead: optimal stopping, exponential moment of stopping time, discrete arcsine law, sequential testing of a fair coin.)
- **Search executed:** `scholar` (`"decision tree" "majority" "stopping time" OR "arcsine" OR "halfspace" error size`) — 10 results returned; surfaced C3 (`arXiv:2606.15237`) and C5 (`arXiv:2201.10350`), both relative (minimizing expected query depth / run-time rather than leaf count $\mathbb{E}[2^\tau]$ or halfspace worst-case size).

### Restatement B (Boolean function analysis / Subcube partitions of Linear Threshold and Regular Functions)
A deterministic decision tree with $L$ leaves is a partition of the Boolean hypercube $\{0,1\}^d$ into $L$ subcubes (a prefix-free binary tree) approximating a linear threshold function (LTF / halfspace) $f \in \mathcal{H}_d$ or a regular (2-monotonic) Boolean function $f \in \mathcal{R}_d$ in Hamming distance $\Pr_{X \sim U_d}[g(X) \ne f(X)] \le \varepsilon$. The claim states that the minimum $\varepsilon$-approximate decision-tree size (and randomized expected leaf count) over all LTFs and regular functions is within universal constants of that of Majority $\mathrm{Maj}_d$, with $\log_2 M_\varepsilon(\mathcal{H}_d) = d\cos^2(\pi\varepsilon) - \frac{1}{2}\log_2(1 + d\cos^2(\pi\varepsilon)) + O(1)$ uniformly on $\varepsilon \in [0,1/2)$, together with a depth-profile dominance theorem comparing regular functions to symmetric threshold functions of at least as balanced bias, and an exact minimax error law $D_r(V_a)$ for depth-$r$ trees. (Search lead: approximate decision tree size, linear threshold functions, regular Boolean functions, majority decision tree size, subcube partition complexity.)
- **Search executed:** `core` (`"decision tree" "linear threshold" "majority" size error`, 4 results, all off-topic), supplemented by `scholar` (`"decision tree" "halfspace" OR "halfspaces" "majority" "approximate" OR "approximating" leaves OR size`, `"decision tree size" "majority" leaves OR binomial OR error`, `"decision tree" "regular" "majority" "threshold" error OR depth OR size`) and `arxiv` — surfaced C2 (`doi:10.1145/3564246.3585199`) and C4 (`arXiv:2312.11540v2`), both relative; no prior proof or refutation of the uniform size law or profile theorem found.

## Searches

| time_utc | engine | query | total | returned |
|---|---|---|---|---|
| 2026-12-31T14:00:08Z | oeis | decision tree majority leaves | 0 | 0 |
| 2026-12-31T14:00:08Z | hexagon | decision tree size majority halfspace error | 0 | 0 |
| 2026-12-31T14:00:08Z | arxiv | all:"decision tree" AND (all:"halfspace" OR all:"linear threshold" OR all:"majority") AND (all:"size" OR all:"leaves") AND all:"error" | 5 | 5 |
| 2026-12-31T14:00:08Z | arxiv | ti:"decision tree complexity of threshold functions" OR (au:Chistopolskaya AND au:Podolskii) | 1 | 1 |
| 2026-12-31T14:00:08Z | datacite | Chistopolskaya AND threshold | 0 | 0 |
| 2026-12-31T14:00:55Z | oeis | 2, 3, 6, 10, 20, 35, 70 | 10+ | 10 |
| 2026-12-31T14:00:57Z | zbmath | Chistopolskaya Podolskii threshold | 3 | 3 |
| 2026-12-31T14:01:24Z | core | title:(On AND the AND decision AND tree AND complexity AND of AND threshold AND functions) | 1 | 1 |
| 2026-12-31T14:01:27Z | scholar | "decision tree" "majority" "stopping time" OR "arcsine" OR "halfspace" error size |  | 10 |
| 2026-12-31T14:01:31Z | core | abstract:(decision AND tree) abstract:(linear AND threshold) abstract:(majority) size error | 4 | 4 |
| 2026-12-31T14:02:11Z | scholar | "decision tree" "halfspace" OR "halfspaces" "majority" "approximate" OR "approximating" leaves OR size |  | 10 |
| 2026-12-31T14:02:14Z | scholar | "decision tree size" "majority" leaves OR binomial OR error |  | 10 |
| 2026-12-31T14:02:20Z | scholar | "decision tree" "regular" "majority" "threshold" error OR depth OR size |  | 10 |
| 2026-12-31T14:02:26Z | arxiv | abs:"decision tree size" AND (abs:"majority" OR abs:"halfspace" OR abs:"threshold") | 1 | 1 |
| 2026-12-31T14:02:36Z | zbmath | decision tree size majority threshold | 6 | 6 |
| 2026-12-31T14:02:41Z | datacite | "decision tree" AND (majority OR halfspace) AND (size OR leaves) | 10 | 10 |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | zbmath | doi:10.1007/s00224-022-10084-x | On the decision tree complexity of threshold functions | relative | In the first part of the paper we consider natural generalization of standard decision tree model: we address decision trees that are allowed to query any function depending on two input bits. We show the first lower bound of the form n - o(n) for an explicit function (namely, the majority function) in this model. We also show that in the decision tree model with AND and OR queries of arbitrary fan-in the complexity of the majority function is n - 1. In the second part of the paper we address parity decision trees that are allowed to query arbitrary parities of input bits. |
| C2 | scholar | doi:10.1145/3564246.3585199 | Randomized versus deterministic decision tree size | relative | We show that the logarithm of the deterministic decision tree size complexity of every total Boolean function on n input variables is at most the fourth power of the logarithm of its bounded-error randomized decision tree size complexity, ignoring a polylogarithmic factor in the input size. |
| C3 | scholar | arXiv:2606.15237 | Optimized Sequential Testing for Binary Ensemble Classifiers | relative | Rather than evaluating all the base models and taking a majority vote, we evaluate the base models sequentially and stop execution when a clear majority emerges. We consider three different notions of optimality for early-stopping strategies that minimize the number of base models executed while controlling the rate of disagreement with the full ensemble. |
| C4 | arxiv | arXiv:2312.11540v2 | On the Trade-off between the Number of Nodes and the Number of Trees in a Random Forest | relative | As a main result, we show that the majority function of n variables can be represented by a bag of T (< n) decision trees each with polynomial size if n-T is a constant, where n and T must be odd (in order to avoid the tie break). |
| C5 | scholar | arXiv:2201.10350 | Noise sensitivity from fractional query algorithms and the axis-aligned Laplacian | relative | We introduce the notion of classical fractional query algorithms, which generalize decision trees in the average-case setting, and can potentially perform better than them. We show that the limiting run-time complexity of a natural class of these algorithms obeys the non-linear partial differential equation min_k d^2 u / dx_k^2 = -2. |

## Not searched

- **OpenAlex API**: In API cooldown until `2026-12-31T19:59:00Z`, so it was not queried.
- **Paywalled print monographs and full texts**: Full text of paywalled journal articles (such as Springer's *Theory of Computing Systems* article `doi:10.1007/s00224-022-10084-x`, whose public abstract settled its scope), print monographs on Boolean function complexity, and unindexed seminar notes or unpublished technical reports were not searched.
