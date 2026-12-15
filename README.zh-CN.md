# ATLAS 论文与实验导航

[English homepage](README.md) · [最新版双语发布页](preprints/2026-12-14/README.md)

**2026 年 12 月 14 日双语预印本** · 两篇主论文，另有七篇专题（五篇研究论文、两份技术报告）。

[主论文](#两篇主论文) · [七篇专题](#七篇专题文章) · [工程与证明总入口](#工程与证明总入口)

## 两篇主论文

### 01 · Transform Your Transformer：ATLAS

跨架构观测、内部干预与推理过程控制。

[中文版 PDF](preprints/2026-12-14/01-Transform-Your-Transformer.zh.pdf) · [英文版 PDF](preprints/2026-12-14/01-Transform-Your-Transformer.en.pdf) · [这篇的资料页](preprints/2026-12-14/README.md#paper-01)

工程与复现: [ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [ModelSandbox](engineering/ModelSandbox/README.md) · [动态图谱与门控核验](reproducibility/repro_02_fmri_pullback_and_gating.py)  
形式化证明: [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L7-L17)

### 02 · 思想钢印

从主论文一的行为干预出发，检验语气、判断与跨情境选择。

[中文版 PDF](preprints/2026-12-14/02-Mental-Stamp.zh.pdf) · [英文版 PDF](preprints/2026-12-14/02-Mental-Stamp.en.pdf) · [这篇的资料页](preprints/2026-12-14/README.md#paper-02)

工程与复现: [行为与状态核验](reproducibility/repro_04_mental_stamp_safety_and_state.py)  
形式化证明: [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L18-L22)

## 七篇专题文章

按主题分类；编号对应最新版文件名。工程与复现链接可指向共享项目。

| 方向 | 文章与资料 | 双语全文 | 工程与复现 | 形式化证明 |
| --- | --- | --- | --- | --- |
| 理论与机制 | [03 · 小导数何时掩盖大效应？](preprints/2026-12-14/README.md#paper-03) | [中文版 PDF](preprints/2026-12-14/03-When-a-Small-Derivative-Hides-a-Large-Effect.zh.pdf) · [英文版 PDF](preprints/2026-12-14/03-When-a-Small-Derivative-Hides-a-Large-Effect.en.pdf) | [RMSNorm 与求积核验](reproducibility/repro_01_rmsnorm_kkt_and_quadrature.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L23-L28) |
| 理论与机制 | [04 · 哪些神经元的作用能跨语言迁移？](preprints/2026-12-14/README.md#paper-04) | [中文版 PDF](preprints/2026-12-14/04-Which-Neural-Units-Transfer-Across-Languages.zh.pdf) · [英文版 PDF](preprints/2026-12-14/04-Which-Neural-Units-Transfer-Across-Languages.en.pdf) | [ModelSandbox](engineering/ModelSandbox/README.md) · [动态图谱与门控核验](reproducibility/repro_02_fmri_pullback_and_gating.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L29-L32) |
| 理论与机制 | [05 · 当思考一直变化却没有进展](preprints/2026-12-14/README.md#paper-05) | [中文版 PDF](preprints/2026-12-14/05-When-Reasoning-Moves-Without-Making-Progress.zh.pdf) · [英文版 PDF](preprints/2026-12-14/05-When-Reasoning-Moves-Without-Making-Progress.en.pdf) | [配对推理与 Hard100 核验](reproducibility/repro_03_cot_physics_and_statistics.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L33) |
| 应用与评测 | [06 · 算对了，为什么没交卷？](preprints/2026-12-14/README.md#paper-06) | [中文版 PDF](preprints/2026-12-14/06-When-a-Correct-Answer-Misses-the-Deadline.zh.pdf) · [英文版 PDF](preprints/2026-12-14/06-When-a-Correct-Answer-Misses-the-Deadline.en.pdf) | [配对推理与 Hard100 核验](reproducibility/repro_03_cot_physics_and_statistics.py) | 无独立 Lean 条目（见复现脚本） |
| 应用与评测 | [07 · 哪一次观测能区分竞争解释？](preprints/2026-12-14/README.md#paper-07) | [中文版 PDF](preprints/2026-12-14/07-Which-Observation-Separates-Competing-Explanations.zh.pdf) · [英文版 PDF](preprints/2026-12-14/07-Which-Observation-Separates-Competing-Explanations.en.pdf) | [精度与取证核验](reproducibility/repro_06_lowbit_eval_and_forensics.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L34-L37) |
| 工程与部署 | [T1 · ATLAS：编程语言与编译器](preprints/2026-12-14/README.md#paper-t1) | [中文版 PDF](preprints/2026-12-14/T1-ATLAS-Language-and-Compiler.zh.pdf) · [英文版 PDF](preprints/2026-12-14/T1-ATLAS-Language-and-Compiler.en.pdf) | [ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [编译与执行核验](reproducibility/repro_05_atlas_compiler_and_seq_emit.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L38) |
| 工程与部署 | [T2 · 模型编辑在部署后何时仍然有效？](preprints/2026-12-14/README.md#paper-t2) | [中文版 PDF](preprints/2026-12-14/T2-Numerical-Precision-and-Deployment.zh.pdf) · [英文版 PDF](preprints/2026-12-14/T2-Numerical-Precision-and-Deployment.en.pdf) | [Basalt-ATLAS](engineering/Basalt-ATLAS/README.md) · [精度与取证核验](reproducibility/repro_06_lowbit_eval_and_forensics.py) | [相关 Lean 结果（03.4）](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L26)；无独立条目 |

## 工程与证明总入口

[ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [ModelSandbox](engineering/ModelSandbox/README.md) · [Basalt-ATLAS](engineering/Basalt-ATLAS/README.md)

[最新版定理与 Lean 源码索引](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md) · [仓库内 Lean 核验套件](formal_lean4/README.md) · [复现指南](REPRODUCIBILITY_GUIDE.md) · [实验数据与运行记录](reproducibility/data_receipts/)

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
