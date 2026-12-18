# A four-term bracket family with quartic least outcome periods

Kim Hutchison

## Mathematical result

We construct a family of ordinary subtraction games indexed by integers $N\ge10$. Each game has a finite set of positive legal moves, and the number of moves is bounded independently of $N$. The losing heap sizes, listed in increasing order, have an explicit representation as a sum of four terms of the form $c\lfloor\alpha n\rfloor$, with rational $c$ and $\alpha$. No sum with fewer than four such terms gives the same sequence at every index $n\ge0$. Four counts the floor terms, not the legal moves.

If $M$ is the largest legal move and $H$ is the least win/loss period, there are fixed positive constants $c_0,C_0$ such that $c_0M^4\le H\le C_0M^4$ throughout the family. The period holds from heap zero and divides every positive eventual period. This answers Question 18 of Larsson and Manabe for four essential floor terms; it does not assert the same result for every number of terms.

## How the proof works

The construction verifies the ordinary game recursion: a heap is losing exactly when no legal move leads to another losing heap. A divisibility argument on the reduced denominators of the slopes excludes representations with three or fewer floor terms. The least-period proof identifies the heap displacement for a shift of the index by the least common multiple of the four reduced slope denominators. It shows that this heap displacement divides every positive eventual period. The denominators are $N,N-1,N-2,N-3$ for $N\ge10$, and the largest legal move is bounded above and below by fixed positive multiples of $N$; the period bounds then give the quartic order.

## Sources and relation to prior work

[Larsson and Manabe, *Additive Subtraction Games*, v2, §7](https://arxiv.org/html/2603.10414v2#S7) pose Question 18 (Q17 in v1).

To the best of the author's knowledge, this work constitutes the first public presentation of a solution to Question 18 establishing a family of ordinary subtraction games whose losing-position representation requires four essential homogeneous rational bracket terms and whose least win/loss period is of order $M^4$, where $M$ is the largest legal subtraction move.

A targeted literature and source-code comparison through December 17, 2026, identified no earlier equivalent proof.

- [*A Subtraction Nim with a Pass*](https://arxiv.org/abs/2605.14321) treats a different game and its displayed family has linear period growth.
- [Zhao, Zhang and Shi, Theorem 1](https://arxiv.org/html/2611.28065v1) gives quadratic least outcome periods for its displayed family.
- [Flammenkamp, *Lange Perioden in Subtraktions-Spielen* (1997), pp. 83–85](https://wwwhomes.uni-bielefeld.de/achim/diss.ps.gz) proves a cubic least win/loss period for an ordinary four-move family. Our claim is not about long periods alone.
- [Pan, v2](https://arxiv.org/abs/2611.31336v2) presents quadratic-period constructions; the [Lean classification](https://arxiv.org/src/2611.31336v2/anc/extensions/full-lean/FullClassification.lean) concerns the fixed base {3,6,17} with one added move. The four-move examples and variable-base extension in the [v2 ancillary sources](https://arxiv.org/src/2611.31336v2/anc) have periods at most quadratic in the largest move.
- [Manabe, *Purely Periodic Three-move Subtraction Games*, v2](https://arxiv.org/html/2609.05358v2) gives three-term bracket representations for covered three-move games.
- [Manabe v3's ancillary statement](https://arxiv.org/src/2609.05358v3/anc/sources/statement_arxiv-2609.05358.lean) and [outcome extension](https://arxiv.org/src/2609.05358v3/anc/lean_replay/outcome_extension.lean) concern necessary rotation conditions for three-move games, not the quartic construction and four-term representation lower bound.

The claim is limited to the stated mathematical result, not first Lean formalization. The ancillary comparison includes targeted statement checks, not an exhaustive proof audit.

## Formalization and verification

[Challenge.lean](Challenge.lean) states the results; [Solution.lean](Solution.lean) provides their proofs. A local Lean v4.35.0-rc2 build and axiom check passed for the two declarations selected in [comparator.json](comparator.json). Palomar verification has not yet run.

## Authorship and production

Kim Hutchison selected the problem and scope and directed the work. ChatGPT assisted with mathematical arguments, Lean proof development, review and verification materials.

## Licence

The original materials in this repository are licensed under Apache-2.0. Cited works and dependencies retain their own terms. See [NOTICE](NOTICE).
