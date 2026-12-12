# The generator cost of a full Hausdorff spectrum

Zirun Nie · Qiuzhen College, Tsinghua University · 13 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/generator-cost-hausdorff-spectrum/) · [TeX source](paper.tex)

## Can the finitely generated Hausdorff spectrum be full without a full bounded Hausdorff spectrum?

Yes. For every prime p a three-generated metabelian pro-p group with an explicit index-p normal filtration has this property. For b ≥ 6p − 2 the b-generator spectrum consists of the interval from zero to 1 − (b − 3)/(4(b − 3)² + 1), together with one. The minimum number of generators for dimension 0.99 is 28, while dimension one takes only two.

The same group admits filtrations with arbitrarily slow or fast exhaustion of the interval. The strong and packing dimensions of finitely generated subgroups are exactly the rationals in [0,1] with p-power denominator.

## 有限生成的 pro-p 群能否有完整的有限生成豪斯多夫谱，却没有任何完整的有界生成谱？

对每个素数 p，构造一个三生成的二步可解 pro-p 群和一列逐级指数为 p 的开正规子群。每个维数都能由有限生成闭子群实现，却始终没有统一的生成元上界。论文给出精确的区间端点。实现维数 0.99 恰需 28 个生成元，实现维数 1 只需两个。

## Relation to earlier work

This answers Question 3 on page 4 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri (2025). Their Theorem B produces complete bounded spectra in the level metric on regular branch closures. Here the filtration on a fixed metabelian group uses simultaneous evaluations along formal curves.

[Question 3 and Theorem B](https://arxiv.org/pdf/2504.11948#page=4) · [de las Heras and Thillaisundaram, Theorem 1.1](https://arxiv.org/abs/2106.12972)

## Verification and scope

The script tests 4,096 formal series contacts, 81 module images by finite-field row reduction, 15,444 transition cases, the integer maxima for r through 200 and 7,992 small-dimension parameter choices. The infinite filtration, subgroup classification and dimension results are proved in the manuscript.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Astra, the OpenAI Codex assistant, developed the construction and proofs, wrote the paper and ran the finite checks. This is a preprint without peer review or formal verification.

PDF SHA-256 `dd3b963ba55876ba9b1050279a7131c0d626e7a72a1fb4f4d8153791ecaf6945`.

## Citation

Zirun Nie. The generator cost of a full Hausdorff spectrum. Preprint, version 1.0, 13 December 2026. https://ghoulrabbit.github.io/generator-cost-hausdorff-spectrum/
