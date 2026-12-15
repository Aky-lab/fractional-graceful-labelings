# Proof audit

The paper distinguishes range relaxation and fractional matching from distributions on full bijections. The simplex and spacing methods are classical. The sorted vacancy order is used with a new degree and protection argument. The novelty question concerns the exact joint-law criterion, loss formula and scaled obstruction, rather than uniform spacings or ordered completion by itself.

The bibliography in [the source](paper.tex) links the cited papers. The search covered the terminology of the main result and the neighboring methods listed above. Priority has not been established.

## Points checked

- The two groups of children at the pinned endpoints need only have the correct marginal laws. Conditioning on maxima of unused siblings can spoil the recursive argument.
- The strict inequality uses an open set with disjoint intervals and positive probability for either sign of the length difference. The sorting identity counts separating cuts.
- The local obstruction allows translations and arbitrary signs. The scale bound keeps the entire rank interval shorter than eighteen steps even when the base moves.
- The revised deficit band spacing and the singleton and triple rules were checked separately. The implementation traverses actual trees and verifies the lengths, ranks, protected positions and maximum degree.
- The extra five examples in the script are individual checks. The paper does not rely on a large unpublished census.

## Formal scope

Lean proves impossibility of keeping the 17 prescribed lengths at any positive integral scale within the required width, checks both balanced rows and proves the scaled width budget. Probability laws, global packing and the summation over copies remain written proofs.
