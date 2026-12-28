# 齿长相差至多一的耙树的闭球覆盖

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology

Repository [AlexZander-666/rake-burning-two-heights](https://github.com/AlexZander-666/rake-burning-two-heights) · v1.0.0 · Object `rake-burning-two-heights/v1.0.0`

[Paper](paper/Rakes.pdf) in `paper/Rakes.pdf` and [source](paper/Rakes.tex) in `paper/Rakes.tex`

## Claim `rake-two-heights-cover`

For integers 0 ≤ a ≤ b ≤ c, n,m ≥ 1 and every ordered bit string ε of length n, take a spine with n gates, a and b extra vertices at its ends, c intervening vertices between consecutive gates and a path of m−1+εᵢ new vertices attached at gate i. If N = a+b+(n−1)c+nm+Σεᵢ ≤ (10^87−1)^2, one closed graph ball of each integer radius from 0 through ⌈√N⌉−1, with centres in the tree, suffices to cover the whole tree simultaneously.

The [Lean proof](https://github.com/AlexZander-666/rake-burning-two-heights/blob/4670d9ed82ac97a5d73e74e0a52b712676aff715/lean/Rake.lean) establishes `Rake.original` of type `Rake.Target` in coordinates and `Rake.graph_original` of type `Rake.GraphTarget` by graph walks. The [expanded contract](https://github.com/AlexZander-666/rake-burning-two-heights/blob/4670d9ed82ac97a5d73e74e0a52b712676aff715/lean/Contract.lean) fixes the quantifiers. Both declarations express the same covering result.

[Verification record](https://github.com/AlexZander-666/rake-burning-two-heights/blob/24c606769cd90287aa36519ea980bebb98bbd324/verification/run.json) · [Build and axiom log](https://github.com/AlexZander-666/rake-burning-two-heights/blob/24c606769cd90287aa36519ea980bebb98bbd324/verification/build.log) · [Kernel replay log](https://github.com/AlexZander-666/rake-burning-two-heights/blob/24c606769cd90287aa36519ea980bebb98bbd324/verification/kernel.log)

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
