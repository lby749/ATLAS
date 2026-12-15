# ATLAS

[简体中文首页](README.zh-CN.md) · [GitHub Release / 版本发布页](https://github.com/lby749/ATLAS/releases/tag/preprint-2026-12-14) · [Per-paper index / 逐篇资料](preprints/2026-12-14/README.md)

**14 December 2026 preprint collection** · Two main papers and seven related articles (five studies and two technical reports).  
**2026 年 12 月 14 日双语预印本** · 两篇主论文、五篇研究专题和两份技术报告。

[Main papers / 两篇主论文](#two-main-papers) · [Related articles / 七篇专题](#seven-related-articles) · [Engineering & proofs / 工程与证明](#engineering-and-proofs)

## Two main papers

### 01 · Transform Your Transformer — ATLAS / ATLAS：定位与调控模型内部计算

Cross-architecture observation, interventions and reasoning control.  
跨架构观测、内部干预与推理过程控制。

[中文 PDF](preprints/2026-12-14/01-Transform-Your-Transformer.zh.pdf) · [English PDF](preprints/2026-12-14/01-Transform-Your-Transformer.en.pdf) · [Article materials / 逐篇资料](preprints/2026-12-14/README.md#paper-01)

Engineering and verification: [ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [ModelSandbox](engineering/ModelSandbox/README.md) · [Dynamic atlas and gating checks](reproducibility/repro_02_fmri_pullback_and_gating.py)  
Formal proofs: [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L7-L17)

**Introduction / 简介**

We began with two questions: what does a native neuron do while a model processes information, and can a trained model use its existing structures to adapt at lower cost? A small intervention changed how a model judged humanity, but it also disturbed a familiar factual answer. And single-unit switches that worked in one model often failed in larger models or other architectures. These failures changed the question: can we work backward from the desired effect to where and when to intervene, while preserving the computations that should remain intact?

Inspired by functional MRI, we observed generation across models of different architectures. We used tokens as a time axis, recording each generated token’s negative log-likelihood (NLL) alongside activation traces and changes in internal state. We then ran a full fMRI-like observation pass on a 35B model and assembled a dynamic atlas for the recorded tasks. This let us compare repeated loops, changing text that still stalled before an answer, and successful transitions to answering.

We followed observation with controlled interventions. A rule that read both topic and intent changed evaluative responses while preserving all 28 control replies verbatim. Under an unchanged budget of 5,120 tokens per problem, adjusting when the model moved into answering raised the correct count from 21 to 57 on a 100-problem mathematics set. On 35 of those 36 newly correct problems, the baseline had produced no scorable answer.

ATLAS organizes these operations into a language for locating, reading, intervening in, and verifying computations inside a trained Transformer. We also tested a first step toward letting the model regulate its own computation: using runtime reports to decide whether to retry. Correct answers went from 31 to 33 on one 45-problem set, with no net gain on another. The point is to make such decisions inspectable and testable, whether they originate with a researcher or with the model.

我们最初有两个问题：一个原生神经元在模型处理信息时究竟做了什么？一个已经训练好的模型，能否利用已有的内部结构，以更低的成本适配新的需求？一次小范围干预改变了模型对人的评价，却波及它原本会答的文学常识。搬到更大的模型或其他架构后，原先有效的单点开关也常常失灵。问题于是变成：能否从想改变的效果反推该动哪里、什么时候动，以及哪些计算应该保留？

我们借鉴功能磁共振成像（fMRI）研究人脑的观测思路，在多个不同架构的模型上追踪生成过程。以词元为时间轴，记录每一步生成词元的负对数似然（NLL），同时追踪内部激活及其状态偏移。最后，我们对一个 35B 模型做了一次全量的类 fMRI 观测，把这些信号对齐，绘制出它在这批任务中的动态活动图谱，用来比较反复复读、措辞不断变化却迟迟未作答，以及顺利转入作答。

我们随后用干预来检验观察。一次实验中，同时读取主题和评价意图再决定是否施加干预，模型对评价题的回应发生了变化，28 道对照题的原答全部逐字保留。在每题同为 5,120 个词元的预算下，调整转入作答的时机，让百道数学题的正确数从 21 增至 57；新增答对的 36 题中，有 35 题在基线没有交出可评分的答案。

ATLAS 把定位、读取、条件干预和核对运行记录组织成一门语言，让人能直接操作训练好的 Transformer。我们也试着把部分调节权交给模型：让它根据运行报告决定是否重试，一个 45 题的题组从答对 31 道增至 33 道，另一组没有净增。这让“模型能否参与调节自己的计算”变成了可以继续检验的问题。

### 02 · Me(n)tal Stamp / 思想钢印

From the first paper’s behavioral findings to tests of tone, judgment and transfer across situations.  
从主论文一的行为干预出发，检验语气、判断与跨情境选择。

[中文 PDF](preprints/2026-12-14/02-Mental-Stamp.zh.pdf) · [English PDF](preprints/2026-12-14/02-Mental-Stamp.en.pdf) · [Article materials / 逐篇资料](preprints/2026-12-14/README.md#paper-02)

Engineering and verification: [Behavior and state verification](reproducibility/repro_04_mental_stamp_safety_and_state.py)  
Formal proofs: [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L18-L22)

**Introduction / 简介**

Can we give a model something like the mental stamp in The Three-Body Problem? The question grew out of the first paper’s experiments on personality and attitudes. The novel suggested a follow-up: after changing a tendency, change the object or the situation and see when the model carries that tendency over. In one example, the model declined the water both times, but its reason changed from not having a body to judging the water dangerous.

We kept the weights frozen and compared a fixed inference-time intervention across offers of water, paraphrases, other offers, and ordinary checks, with baseline, system-prompt, and random-direction controls. The exclusionary wording criterion was met on 16 of 16 direct water prompts for one model and 9 of 16 for the other. Both also met it on 14 of 16 non-water offers. With the same intervention and an added topic gate, non-water matches dropped to zero in both models. One water reply stayed identical even though the two conditions had very different effects across the full test set.

The paper reuses some of the first paper’s personality, tone and option-order experiments, then adds paired tests across situations to measure tone, reasons and choices separately. Two warm answers can disagree over whether to correct a false premise. Likewise, in 24 scenarios, two conditions each chose evacuation nine times, yet disagreed on 12 individual cases. The first paper asks how to operate on model computations. This one asks when an induced tendency takes effect, and whether it changes the wording, the reason, or the decision itself.

既然我们已经能改变模型的性格和态度，能不能也给它刻下一种像《三体》里那样的「思想钢印」？这个问题从 A 篇已经做出的行为实验接着往下走。小说给了一个设问：先改变模型的一种倾向，再换对象或情境，看它会不会把这种倾向带过去。有一次，模型前后都没接受那杯水，但理由从「我没有身体」变成了「这杯水有毒」。

实验冻结权重，让直接递水、改述、其他邀请和普通能力题共用同一套生成期干预，并设基线、系统提示和随机方向对照。两款模型在直接递水题上分别有 16/16 和 9/16 命中排斥措辞，非水邀请则同为 14/16。保留干预、只加主题门之后，两款模型对非水邀请的命中都降到 0/16。有一道递水题加门前后答文一字未变，整组题受到的影响却不同。这让我们看见多少选择性来自模型的反应、多少来自程序替它做的筛选。

论文沿用了 A 篇中部分性格、语气与选项换序实验，再用同题配对把问题扩展到新的情境，分记语气、理由和选择。面对同一个错误前提，两份温和的答文，一份纠正，另一份附和。在 24 个跨情境题里，两种设置都选择撤离 9 次，但有 12 道题逐题选择不同。A 篇问怎样操作模型内部的计算；这一篇接着问，这种操作留下的倾向什么时候起作用，以及最后改的是措辞、解释，还是取舍本身。

## Seven related articles

Grouped by topic. IDs match the current release filenames. Engineering and verification links may point to shared projects.

| Area / 方向 | Article / 文章 | PDF | Engineering & verification / 工程与复现 | Formal proofs / 证明 |
| --- | --- | --- | --- | --- |
| Theory / 理论与机制 | [03 · When a small derivative hides a large effect / 小导数何时掩盖大效应？](preprints/2026-12-14/README.md#paper-03) | [中文 PDF](preprints/2026-12-14/03-When-a-Small-Derivative-Hides-a-Large-Effect.zh.pdf) · [English PDF](preprints/2026-12-14/03-When-a-Small-Derivative-Hides-a-Large-Effect.en.pdf) | [RMSNorm and quadrature checks](reproducibility/repro_01_rmsnorm_kkt_and_quadrature.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L23-L28) |
| Theory / 理论与机制 | [04 · Which neural units transfer across languages? / 哪些神经元的作用能跨语言迁移？](preprints/2026-12-14/README.md#paper-04) | [中文 PDF](preprints/2026-12-14/04-Which-Neural-Units-Transfer-Across-Languages.zh.pdf) · [English PDF](preprints/2026-12-14/04-Which-Neural-Units-Transfer-Across-Languages.en.pdf) | [ModelSandbox](engineering/ModelSandbox/README.md) · [Dynamic atlas and gating checks](reproducibility/repro_02_fmri_pullback_and_gating.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L29-L32) |
| Theory / 理论与机制 | [05 · When reasoning moves without making progress / 当思考一直变化却没有进展](preprints/2026-12-14/README.md#paper-05) | [中文 PDF](preprints/2026-12-14/05-When-Reasoning-Moves-Without-Making-Progress.zh.pdf) · [English PDF](preprints/2026-12-14/05-When-Reasoning-Moves-Without-Making-Progress.en.pdf) | [Paired reasoning and Hard100 checks](reproducibility/repro_03_cot_physics_and_statistics.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L33) |
| Applications / 应用与评测 | [06 · When a correct answer misses the deadline / 算对了，为什么没交卷？](preprints/2026-12-14/README.md#paper-06) | [中文 PDF](preprints/2026-12-14/06-When-a-Correct-Answer-Misses-the-Deadline.zh.pdf) · [English PDF](preprints/2026-12-14/06-When-a-Correct-Answer-Misses-the-Deadline.en.pdf) | [Paired reasoning and Hard100 checks](reproducibility/repro_03_cot_physics_and_statistics.py) | No separate Lean entry; see verification code |
| Applications / 应用与评测 | [07 · Which observation separates competing explanations? / 哪一次观测能区分竞争解释？](preprints/2026-12-14/README.md#paper-07) | [中文 PDF](preprints/2026-12-14/07-Which-Observation-Separates-Competing-Explanations.zh.pdf) · [English PDF](preprints/2026-12-14/07-Which-Observation-Separates-Competing-Explanations.en.pdf) | [Precision and forensics checks](reproducibility/repro_06_lowbit_eval_and_forensics.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L34-L37) |
| Engineering / 工程与部署 | [T1 · ATLAS: language and compiler / ATLAS：编程语言与编译器](preprints/2026-12-14/README.md#paper-t1) | [中文 PDF](preprints/2026-12-14/T1-ATLAS-Language-and-Compiler.zh.pdf) · [English PDF](preprints/2026-12-14/T1-ATLAS-Language-and-Compiler.en.pdf) | [ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [Compiler and execution checks](reproducibility/repro_05_atlas_compiler_and_seq_emit.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L38) |
| Engineering / 工程与部署 | [T2 · When does a model edit survive deployment? / 模型编辑在部署后何时仍然有效？](preprints/2026-12-14/README.md#paper-t2) | [中文 PDF](preprints/2026-12-14/T2-Numerical-Precision-and-Deployment.zh.pdf) · [English PDF](preprints/2026-12-14/T2-Numerical-Precision-and-Deployment.en.pdf) | [Basalt-ATLAS](engineering/Basalt-ATLAS/README.md) · [Precision and forensics checks](reproducibility/repro_06_lowbit_eval_and_forensics.py) | [Related Lean result (03.4)](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L26); no separate entry |

## Engineering and proofs

**Engineering and proof releases / 工程与证明发布：** [ATLAS_Lang](https://github.com/lby749/ATLAS_Lang) ([Release / 发布](https://github.com/lby749/ATLAS_Lang/releases/tag/engineering-2026-12-14)) · [ModelSandbox](https://github.com/lby749/ModelSandbox) ([Release / 发布](https://github.com/lby749/ModelSandbox/releases/tag/engineering-2026-12-14)) · [Basalt-ATLAS](https://github.com/lby749/Basalt-ATLAS) ([Release / 发布](https://github.com/lby749/Basalt-ATLAS/releases/tag/engineering-2026-12-14)) · [Lean proofs / 形式化证明](https://github.com/lby749/ATLAS-Formal-Proofs) ([Release / 发布](https://github.com/lby749/ATLAS-Formal-Proofs/releases/tag/proofs-2026-12-14))

[ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [ModelSandbox](engineering/ModelSandbox/README.md) · [Basalt-ATLAS](engineering/Basalt-ATLAS/README.md)

[Current theorem-to-Lean index](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md) · [Bundled Lean verification suite](formal_lean4/README.md) · [Reproduction guide](REPRODUCIBILITY_GUIDE.md) · [Experimental data and receipts](reproducibility/data_receipts/)

## Contact / 联系方式

- **Project contact / 项目联系人：** [cuasml@gmail.com](mailto:cuasml@gmail.com) · Typically active at night, Beijing time / 通常北京时间夜间活动
- **Team member / 课题组成员：** [23320261154898@stu.xmu.edu.cn](mailto:23320261154898@stu.xmu.edu.cn) · Typically active during the day, Beijing time / 通常北京时间白天活动

## Acknowledgments / 致谢

### Research that directly shaped this work / 直接启发本研究的工作

1. **lyra — [Evil Qwen / 邪恶千问](https://x.com/_lyraaaa_/status/2113833330429083662).** The original public experiment and [neuron-explorer](https://github.com/lyramakesmusic/neuron-explorer) gave us a concrete result to reproduce: a small, localized intervention can change behavior. We thank **Shmuel Amar** for the independent [evil-qwen reproduction](https://github.com/shmuelamar/evil-qwen), and **opal and lyra** for the public [neuronary](https://neuronary.org/about/) calibration reference. Our subsequent comparisons asked what else changes and which responses can be preserved.  
   **致谢 lyra 的「邪恶千问」原始实验及 neuron-explorer。** 这项公开实验给了我们一个具体的复现起点：少数内部单元的局部改动就能改变模型行为。也感谢 Shmuel Amar 的独立复现，以及 opal 和 lyra 在 neuronary 公开的标定资料。我们从这里继续追问：哪些行为会跟着变，哪些原有计算可以保住？

2. **Nick Cammarata — [Neural Networks Are Already Clean](https://already-clean.goodfire.com/) and [earlier neuron-interpretability work at OpenAI](https://openai.com/index/language-models-can-explain-neurons-in-language-models/).** This line of work motivated us to study native units directly: record their activity, trace it across tasks and test suspected functions through intervention. Cammarata’s essay was published by Goodfire; the earlier study was conducted at OpenAI.  
   **致谢 Nick Cammarata。** 他在 Goodfire 发表的《Neural Networks Are Already Clean》，以及他参与的 OpenAI 早期神经元可解释性工作，启发我们从模型的原生单元出发，追踪活动并用干预检验对功能的猜想。

### Related ideas and methods / 相关思路与方法

- **Runyuan Cai and colleagues — [GPA](https://arxiv.org/abs/2601.10770):** a shared model for speech recognition, synthesis and conversion gave us a way to frame cross-modal comparisons. / 为在同一模型中比较语音识别、合成和转换过程提供了参考。
- **Nina Rimsky and colleagues — [Contrastive Activation Addition](https://arxiv.org/abs/2312.06681); Runjin Chen, Andy Arditi, Henry Sleight, Owain Evans and Jack Lindsey — [Persona Vectors](https://arxiv.org/abs/2507.21509):** references for contrastive directions and for measuring behavioral traits separately. / 为对比激活方向的构造，以及分别测量语气、迎合等行为倾向提供了方法参考。
- **Xinting Huang and colleagues — [Decompiling Transformers to RASP](https://proceedings.mlr.press/v306/huang26b.html):** a reference for reasoning about Transformer computation in program form. / 为以程序形式理解 Transformer 内部计算提供了参照。
- **Liu Cixin — *The Dark Forest*:** the thought experiment behind the opening question of *Me(n)tal Stamp*. / 《三体Ⅱ·黑暗森林》给了《思想钢印》最初的实验设问。

### Model developers and released checkpoints / 模型团队与开放权重

We thank the teams that released the checkpoints used in the experiments below. / 感谢以下团队开放模型权重，让我们能在本地记录激活、做配对干预，并跨架构复核。

- **[Alibaba Cloud Qwen / 阿里云通义千问团队](https://huggingface.co/Qwen)** — Qwen2.5, Qwen3, Qwen3.5 and the Qwen 35B mixture-of-experts checkpoints reported in the papers. The recorded runs include Qwen2.5-0.5B/1.5B/7B/14B, Qwen3-1.7B/8B, Qwen3.5-0.8B/2B/4B/9B/27B and 35B-A3B checkpoints, and Qwen4-35B-A3B. These were used across behavioral interventions, activation mapping, reasoning-budget experiments and numerical-precision checks. / 千问是这组研究的主要实验平台。从 0.5B、0.8B 等小模型到 35B-A3B 的混合专家模型，分别用于行为干预、激活图谱、推理预算及数值精度实验。
- **[Google Gemma team](https://huggingface.co/google)** — Gemma 4 26B A4B Instruct; **[NVIDIA Nemotron team](https://huggingface.co/nvidia)** — Nemotron 3 Nano 30B A3B; **[Liquid AI](https://huggingface.co/LiquidAI)** — LFM2.5 1.2B and LFM2.5 24B A2B. These checkpoints supported cross-architecture behavior, option-order and state comparisons. / 感谢 Google Gemma、NVIDIA Nemotron 和 Liquid AI 团队提供用于跨架构行为、选项换序与状态比较的模型。
- **[Z.ai / 智谱 GLM 团队](https://huggingface.co/zai-org)** — GLM-5.3-Flash for an additional cross-family paired evaluation. / GLM-5.3-Flash 用于补充的跨模型家族配对评测。

Model names and checkpoint identifiers are tied to the corresponding experiment; licenses follow the individual model distributions. / 各实验对应的检查点以论文与运行记录为准，许可遵循各模型的发布条款。

### Open-source infrastructure / 开源基础设施

- **[Basalt](https://github.com/jesdga95/basalt) — jesdga95 and the upstream contributors / 上游作者及贡献者。** Basalt is the upstream inference engine. Basalt-ATLAS is the downstream integration used for ATLAS runtime, numerical-parity and throughput checks on RTX 5070 and Colab T4. / 感谢 jesdga95 与 Basalt 上游贡献者提供推理引擎；Basalt-ATLAS 是本项目的适配版，用于 RTX 5070 与 Colab T4 上的运行、数值一致性及吞吐验证。
- **[Lean 4](https://github.com/leanprover/lean4)** and **[SymPy](https://github.com/sympy/sympy):** formal proof checking and separate symbolic verification, respectively. / 分别用于形式化机检和独立的符号核验。
- **[PyTorch](https://github.com/pytorch/pytorch), [NumPy](https://github.com/numpy/numpy), [SciPy](https://github.com/scipy/scipy), [Matplotlib](https://github.com/matplotlib/matplotlib), [pypdf](https://github.com/py-pdf/pypdf)** and **[PyMuPDF](https://github.com/pymupdf/PyMuPDF):** model experiments, numerical and statistical verification, scientific figures and PDF checks. / 用于模型实验、数值和统计核验、科研绘图及 PDF 检查。

### AI-assisted engineering and editing / AI 工具协作

OpenAI Codex supported local engineering, document builds and repository checks; Google Antigravity supported exploratory experiments and documentation; ChatGPT Dot supported coordination, manuscript introductions and release checks; DSH supported experiment runs and evidence organization. / Codex 协助本地工程、论文构建与发布核验；反重力协助研究探索、实验迭代与记录整理；Dot 协助跨会话协调、简介整理和交付核验；DSH 协助实验执行与证据整理。此处记录工具协作，不列为论文作者。
