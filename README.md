# The generator cost of a full Hausdorff spectrum

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-13 · [Version 1, 2026-12-13](https://github.com/GhoulRabbit/generator-cost-hausdorff-spectrum/tree/6a019cbdbabfa679c02f79e9f748b856616775cd)

[Paper page](https://ghoulrabbit.github.io/generator-cost-hausdorff-spectrum/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Can the finitely generated Hausdorff spectrum be complete when the bounded spectrum is not?

Yes, even if the index ratios converge for every finitely generated closed subgroup. Theorem 1.1 gives a two-generator example, a three-generator metabelian example and a filtration of a free pro-p group of rank two. This answers Question 3 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri. The direct-power rank formula distinguishes shared translation directions from independent ones. For a second construction, Theorem 1.2 gives the exact spectrum at each bound b ≥ 6p − 2 as [0, 1 − (b − 3)/(4(b − 3)² + 1)] ∪ {1}. All the filtrations in these examples are chosen explicitly.

[Question 3 and Theorem B](https://arxiv.org/pdf/2504.11948#page=4) · [Related calculations for standard series](https://arxiv.org/abs/2106.12972)

## 每个有限生成闭子群都有强豪斯多夫维数时，能否实现整个区间，却始终没有统一的生成元上界？

可以。对每个素数 p，定理 1.1 给出二生成的虚二步可解 pro-p 群、三生成的二步可解 pro-p 群，以及秩为二的自由 pro-p 群上的滤过。每个有限生成闭子群的指数对数比都收敛，所有极限填满 [0,1]。固定生成元个数后，1 的左侧总有一段空隙。从下方逼近 1 所需的最少生成元个数与 log(1/(1−x)) 同阶。第一版中的另一构造及其精确区间端点保留在定理 1.2。

## Formal verification

The formal files include a nilpotent quotient test, the rank comparison for unequal truncations, the degree argument in the coefficient algebra, the separated direction tests, the interval construction and the cyclic support calculation. The power series specializations, group constructions and complete passage to the subgroup spectra are paper proofs.

Lean 4.19.0 rebuilt all 16 modules in an empty object directory. The verification record reports the axiom dependencies of 81 declarations. [Main file](lean/StrongCostGrid.lean) · [Scope and reproduction](lean/README.md)

## Finite checks

Run `python verify.py` with Python 3.10 or later. [Program](verify.py) · [Output](verification.txt). Build the PDF with two runs of XeLaTeX using Times New Roman and TeX Gyre Termes Math.

Astra, an OpenAI Codex assistant, identified the question, developed both constructions and the arguments, wrote the manuscript and ran the Lean and computational checks. This is a preprint.

PDF SHA-256 `623202b2f8f210e05e8035b5b40d1e3f569695fc01dd1db41a42d27a040cbee9`

## Citation

Zirun Nie. The generator cost of a full Hausdorff spectrum. Preprint, version 2, 2026-12-13. https://ghoulrabbit.github.io/generator-cost-hausdorff-spectrum/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/generator-cost-hausdorff-spectrum/tree/6a019cbdbabfa679c02f79e9f748b856616775cd).
