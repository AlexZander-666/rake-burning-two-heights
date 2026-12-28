# Closed-ball covers for rakes with two consecutive tooth lengths

**齿长相差至多一的耙树的闭球覆盖** · v1.0.0

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology

[Paper in Chinese](paper/Rakes.pdf) · [TeX](paper/Rakes.tex) · [Formal statement](lean/Contract.lean) · [Proof and verification record](ANNOUNCEMENT.md)

Take a path with n gates spaced c+1 edges apart and end segments of lengths a and b, where 0 ≤ a ≤ b ≤ c. At each gate attach a path of either m−1 or m new vertices, in any order, with n,m ≥ 1. For N ≤ (10^87−1)^2 vertices we construct a cover using each radius from 0 to ⌈√N⌉−1 once. The proof handles zero-length teeth, equal lengths and a single gate. Centres may coincide. The aim is a cover, with no optimality claim.

This question extends the equal-tooth setting of [Eichhorn, Zhang and Zhukova](https://arxiv.org/abs/2612.17645v1). Filling in all short teeth can change the budget. In §9 of the paper both orders 010 and 100 have 49 vertices and need only seven available radii. Padding gives 51 vertices. A cut used for the first order misses a tip in the second. The proof tracks the actual terminal tooth, pairs of radii and the set left for the remaining tree.

## Reproduction

Use a fresh checkout, Python 3.10 or newer and the Lean 4.33.1 toolchain in lean/lean-toolchain. The project has no external Lake packages. Its internal Lake package version is 0.1.0. The distribution version is v1.0.0. Run at the repository root with a new output directory and ordinary Python assertions enabled.

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py ../rake-check
cmp verification/build.log ../rake-check/build.log
cmp verification/kernel.log ../rake-check/kernel.log
```

The last two commands compare the recorded run byte for byte. Toolchain and architecture banners may differ on other systems. The script builds the project from source, checks the axiom lists of 616 named declarations in [Audit](lean/Audit.lean) and invokes leanchecker on each of the 32 modules. It uses the installed standard library. The proof imports no numerical certificate. For a typeset copy use XeLaTeX twice on paper/Rakes.tex with Noto Serif CJK SC installed.

## Reading the proof

- [Model](lean/Rake/Model.lean) defines the tree and proves the distance formula by a walk lower bound and a matching walk. A vertex has spine coordinate x and depth d. There is one centre function chosen before the vertex quantifier. The inequality in budget_spec characterizes the least k with N ≤ k² for positive N.
- [Trim](lean/Rake/Trim.lean) and [Bridge](lean/Rake/Bridge.lean) reduce long and short teeth. The short case uses a list of column heights. [Forest](lean/Rake/Forest.lean) proves the needed path-forest bound by removing paths or path segments, using the approach of [Tan and Teh](https://arxiv.org/abs/1910.04399v1). These arguments specialize the paper's auxiliary results to what the main theorem uses.
- [Direct](lean/Rake/Direct.lean) and [Slide](lean/Rake/Slide.lean) allocate radii along the spine. [EndCut](lean/Rake/EndCut.lean) and [Wide](lean/Rake/Wide.lean) handle end cuts. [Narrow](lean/Rake/Narrow.lean) treats adjacent gates. [Combine](lean/Rake/Combine.lean) assembles the induction and [Rake](lean/Rake.lean) closes the targets.
- The paper describes a construction. The formal statements assert existence and do not require a program for extracting the centres.

## Credits and rights

左博文负责解题思路与研究流程，罗小娟把关整体研究方向。由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

[Apache-2.0 for software](LICENSE) · [Article rights](paper/RIGHTS.md) · [Citation](CITATION.cff)
