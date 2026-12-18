# A four-term bracket family with quartic least outcome periods

Kim Hutchison

## Mathematical results

This development concerns ordinary subtraction games with finite sets of positive moves. The selected Lean candidate states a fixed-four construction with least outcome periods of quartic order in the largest move and an exact four-term homogeneous rational bracket representation. The minimality claim is that fewer terms do not suffice in the class specified by the theorem.

The result addresses Question 18 of Larsson and Manabe's *Additive Subtraction Games* (Q17 in v1). It does not address the seeded question or claim a theorem for every number of bracket terms.

## Proof structure

The proof establishes the representation, proves the lower bound on the number of terms, and derives the least-period growth estimate.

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

The exact module-format Lean sources compiled locally with Lean v4.35.0-rc2. The Challenge and Solution printed the same types for the two selected declarations, and the Solution axiom reports contained only permitted axioms. Comparator and hosted registry verification have not yet run.

## Authorship and production

Kim Hutchison selected the problem and scope and directed the work. ChatGPT assisted with mathematical arguments, Lean proof development, review and verification materials.

## Licence

Apache-2.0 is the selected licence for original files that clear the release rights review. Cited sources and third-party dependencies retain their own terms. See NOTICE.
