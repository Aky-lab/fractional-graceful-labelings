# Fractional graceful labelings of trees and a linear obstruction to rounding

[Read the paper](paper.pdf) · [TeX source](paper.tex) · [Lean checks](Checks.lean) · [Change log](CHANGELOG.md)

A prescribed extreme edge is compatible with exact expected length counts on every tree. Part I characterizes joint agreement. Part II constructs an obstruction to rounding a fixed edge assignment on subcubic trees.

The two-row obstruction allows arbitrary signs and fixes a single length assignment. The uniform laws use alternating signs with varying assignments. No impossibility of graceful labeling is implied.

## Reproduce the checks

From the repository root, use Python 3.11 or later with assertions enabled and Lean 4.36.0 via elan. The Python scripts use only the standard library. The Lean file imports Std. No private research checkout is needed.

```sh
python check.py
lean -DwarningAsError=true Checks.lean
tectonic paper.tex
```

The last command rebuilds the PDF with Tectonic. An initial build may download TeX resources. The verification commands are independent of TeX.

## Scope of verification

Lean proves impossibility of keeping the 17 prescribed lengths at any positive integral scale within the required width, checks both balanced rows and proves the scaled width budget. Probability laws, global packing and the summation over copies remain written proofs. Each exported theorem has an axiom report. No claim of full formalization or independent human review is made.

[Proof audit and literature boundaries](AUDIT.md) gives the checks behind this version.

## Contact

Akram Younso directed this project. AI agents developed the proofs, implementation and exposition. The [version 1.0 archive](https://github.com/Aky-lab/fractional-graceful-labelings/releases/tag/v1.0) includes the verification files. The manuscript and TeX source are available under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

## Research support

We welcome access to computation and research tools for independent verification and formalization. Interested laboratories can reach [Akram Younso](mailto:AkramYounso@protonmail.com).
