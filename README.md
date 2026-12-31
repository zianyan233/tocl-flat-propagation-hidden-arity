# When propagation cannot be represented by flat rules

[Zenodo archive](https://doi.org/10.5281/zenodo.25835032)

**Independent preprint · 2026-12-30** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Wittocx, Denecker and Bruynooghe, TOCL 14(3), §6.2.2, A:32](https://www.cs.utexas.edu/~tocl/a/466.pdf#page=32). Negative for uniform finite rule sets under the same-signature least-model equality of §4.2, Proposition 4.7. One positive recursion and one INF sentence defeat every finite first-order theory on the original signs, even on finite three-valued seeds. For each rule list without built-ins, all endpoints of at least one parity beyond an explicit threshold fail. At fixed size N, allowing size-specific rules, the optimal quantifier rank for this example is log₂ N + O(1) without built-ins. A separate circuit proof rules out uniform finite theories even with input-independent numerical relations. On arbitrary unordered domains, even projection fails under the transfinite extension. On finite unordered three-valued inputs, with updates monotone in all signs, binary hidden relations are necessary and sufficient for this example. Other systems require exactly arity k for each k ≥ 2, varying the visible signature. No exclusion of unrestricted system-dependent hidden arity on finite domains, infinite schemes on finite inputs or nested fixed points. The underlying step-two parity graph is known (CslibFrontier); the argument tests the seed via least-model equality. No priority claim.

[Wittocx、Denecker、Bruynooghe，TOCL 14(3)，§6.2.2，A:32](https://www.cs.utexas.edu/~tocl/a/466.pdf#page=32)。按 §4.2 命题 4.7 同签名最小模型等式，统一有限规则集不能表示全部混合系统。一个正递归定义和一条 INF 句足以排除原签名上一切有限一阶理论，有限三值种子即足够。对每张无内建关系的规则表，从显式阈值起至少有一整类奇数或偶数端点全部失败。另证在无内建关系时，若允许按域大小 N 另选规则，此例的最优量词秩为 log₂ N + O(1)。另一电路证明排除带有输入无关数值关系的统一有限理论。无序一般域的超限延伸下，允许投影仍不行。另证有限无序域的三值输入上对全体符号单调更新时，此例恰需二元辅助关系；每个 k≥2 另有恰需 k 元的系统，可见签名随 k 改变。不排除在有限域按系统任取辅助元数、在有限输入上使用无限规则模式或使用嵌套不动点。步二奇偶图已有公开形式化（CslibFrontier）；本稿通过最小模型等式检验种子。不主张首创。

## Verification

From a trusted source tree and environment run sh verify.sh. Preinstall Lean 4.36.0 and Python 3 on PATH. Tested with nonempty LEAN_PATH set to the installed Lean library directory containing Std. The wrapper prepends the project directory to LEAN_PATH, runs lean --version, lean -j1 Key.lean and python3 -B check.py via PATH. The Lean source checks the version. If LEAN_PATH is unset or empty, the wrapper invokes lake env and requires a nonempty path before re-entry. This untested branch requires a configured Lake project; the portable lakefile.toml declares a Mathlib Git dependency despite the Std-only import. Pre-provision the toolchain, dependencies and build products; resolution or downloads may otherwise occur. No environment clearing, Python isolation or offline guarantee. 40 axiom reports, standard axioms only. Lean covers positive-edge seeds, batch semantics, closure, finite FO and rule-list nonrepresentation, failureTail, formulaSizeBound and rankLower. Paper only: source interpretation, transfinite extension, general three-valued upper bounds, circuit proof, compactness and projected arity results. Regression: 19,767 edge seeds, 6,588 full inputs, 27 singleton least-model checks, 1,326 reset targets and 510 bit strings, with overlap. Separate PDF build: tectonic --only-cached --untrusted paper/main.tex.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [J. Wittocx, M. Denecker and M. Bruynooghe · TOCL 14(3), 17:1–17:45 (2013)](https://doi.org/10.1145/2499937.2499938)
- [Public journal manuscript · §6.2.2, A:32, unnumbered question](https://www.cs.utexas.edu/~tocl/a/466.pdf#page=32)
- [Representation convention · §4.2, Proposition 4.7](https://www.cs.utexas.edu/~tocl/a/466.pdf#page=17)
- [Extended preprint · p. 28](https://arxiv.org/pdf/1008.2121#page=28)
- [Wittocx, Mariën and Denecker · KR 2008](https://cdn.aaai.org/KR/2008/KR08-011.pdf)
- [H. Vlaeminck, J. Wittocx, J. Vennekens, M. Denecker and M. Bruynooghe · An Approximative Inference Method for Solving ∃∀SO Satisfiability Problems · JELIA 2010, LNCS 6341, 326–338](https://doi.org/10.1007/978-3-642-15675-5_28)
- [JELIA author manuscript · Definition 6, p. 10](https://lirias.kuleuven.be/retrieve/edeb04d3-f7d9-4ca4-a2f1-2b4c96326d93#page=10)
- [H. Vlaeminck, J. Vennekens, M. Denecker and M. Bruynooghe · An Approximative Inference Method for Solving ∃∀SO Satisfiability Problems · JAIR 45 (2012), 79–124](https://doi.org/10.1613/jair.3658)
- [JAIR author manuscript · §5.2](https://lirias.kuleuven.be/retrieve/0130f363-b65e-4e5b-bdbc-87e4a7fbac1a#page=22)
- [Grädel · Algorithmic Model Theory, Theorems 5.15–5.16](https://logic.rwth-aachen.de/files/AMT-WS13/script.pdf#page=84)
- [Grohe · Arity hierarchies, Ann. Pure Appl. Logic 82 (1996)](https://doi.org/10.1016/0168-0072(95)00072-0)
- [Furst, Saxe and Sipser · Parity, circuits, and the polynomial-time hierarchy · Mathematical Systems Theory 17 (1984), 13–27, Theorem 3.3](https://wiki.epfl.ch/edicpublic/documents/Candidacy%20exam/Furst%20Saxe%20Sipser%20-%201984%20-%20Parity%20circuits%20and%20the%20polynomial-time%20hierarchy.pdf)
- [Extended preprint · finite rule-set syntax, §4.2, p. 14](https://arxiv.org/pdf/1008.2121#page=14)
- [Fagin, Lenchner, Vyas and Williams · MFCS 2022, Art. 48](https://doi.org/10.4230/LIPIcs.MFCS.2022.48)
- [CslibFrontier · Hanf locality and acyclicity](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/FirstOrder/Locality/GraphProperties.html)
- [CslibFrontier · Ehrenfeucht–Fraïssé, stepTwoTopBotArcFormula](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/FirstOrder/EhrenfeuchtFraisse/GraphProperties.html)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
