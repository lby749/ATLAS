# ATLAS · Current bilingual preprints / 最新版双语发布

[English homepage](../../README.md) · [中文首页](../../README.zh-CN.md) · [Earlier eight papers / 历史八篇](../legacy-eight/README.md)

14 December 2026 / 2026 年 12 月 14 日。两篇主论文、五篇专题研究论文和两份技术报告，共 18 份匿名双语预印本。

[Main papers / 主论文](#two-main-papers) · [Related articles / 专题](#seven-related-articles) · [Proofs and reproduction / 证明与复现](#proofs-and-reproduction)

## Two main papers

<a name="paper-01"></a>

### 01 · Transform Your Transformer：ATLAS / Transform Your Transformer — ATLAS

跨架构观测、内部干预与推理过程控制。 Cross-architecture observation, interventions and reasoning control.

- **Paper / 论文：** [中文版 PDF](01_Transform_zh.pdf) · [英文版 PDF](01_Transform_en.pdf)
- **Engineering & verification / 工程与复现：** [ATLAS_Lang](../../engineering/ATLAS_Lang/README.md) · [ModelSandbox](../../engineering/ModelSandbox/README.md) · [动态图谱与门控核验](../../reproducibility/repro_02_fmri_pullback_and_gating.py)
- **Formal proofs / 形式化证明：** [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L7-L17)

<a name="paper-02"></a>

### 02 · 思想钢印 / Me(n)tal Stamp

从主论文一的行为干预出发，检验语气、判断与跨情境选择。 From the first paper’s behavioral findings to tests of tone, judgment and transfer across situations.

- **Paper / 论文：** [中文版 PDF](02_Mental_Stamp_zh.pdf) · [英文版 PDF](02_Mental_Stamp_en.pdf)
- **Engineering & verification / 工程与复现：** [行为与状态核验](../../reproducibility/repro_04_mental_stamp_safety_and_state.py)
- **Formal proofs / 形式化证明：** [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L18-L22)

## Seven related articles

编号对应本次交接版。工程和核验代码可跨文共用；没有对应 Lean 条目的文章单独注明。

### Theory and mechanisms / 理论与机制

<a name="paper-03"></a>

#### 03 · 小导数何时掩盖大效应？ / When a small derivative hides a large effect

RMSNorm 几何、归因、精度与视觉适配。 RMSNorm geometry, attribution, precision and visual adaptation.

- **Paper / 论文：** [中文版 PDF](03_Geometry_zh.pdf) · [英文版 PDF](03_Geometry_en.pdf)
- **Engineering & verification / 工程与复现：** [RMSNorm 与求积核验](../../reproducibility/repro_01_rmsnorm_kkt_and_quadrature.py)
- **Formal proofs / 形式化证明：** [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L23-L28)

<a name="paper-04"></a>

#### 04 · 哪些神经元的作用能跨语言迁移？ / Which neural units transfer across languages?

原生活动图谱、专家路由与选择性删除。 Native activation maps, expert routing and selective deletion.

- **Paper / 论文：** [中文版 PDF](04_Mapping_zh.pdf) · [英文版 PDF](04_Mapping_en.pdf)
- **Engineering & verification / 工程与复现：** [ModelSandbox](../../engineering/ModelSandbox/README.md) · [动态图谱与门控核验](../../reproducibility/repro_02_fmri_pullback_and_gating.py)
- **Formal proofs / 形式化证明：** [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L29-L32)

<a name="paper-05"></a>

#### 05 · 当思考一直变化却没有进展 / When reasoning moves without making progress

状态动力学、复读与从思考转入作答。 State dynamics, repetition and the transition to an answer.

- **Paper / 论文：** [中文版 PDF](05_Thinking_zh.pdf) · [英文版 PDF](05_Thinking_en.pdf)
- **Engineering & verification / 工程与复现：** [配对推理与 Hard100 核验](../../reproducibility/repro_03_cot_physics_and_statistics.py)
- **Formal proofs / 形式化证明：** [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L33)

### Applications and evaluation / 应用与评测

<a name="paper-06"></a>

#### 06 · 算对了，为什么没交卷？ / When a correct answer misses the deadline

固定生成预算下的百题配对评测。 Paired mathematics evaluation under a fixed generation budget.

- **Paper / 论文：** [中文版 PDF](06_Deadline_zh.pdf) · [英文版 PDF](06_Deadline_en.pdf)
- **Engineering & verification / 工程与复现：** [配对推理与 Hard100 核验](../../reproducibility/repro_03_cot_physics_and_statistics.py)
- **Formal proofs / 形式化证明：** 无独立 Lean 条目（见复现脚本）

<a name="paper-07"></a>

#### 07 · 哪一次观测能区分竞争解释？ / Which observation separates competing explanations?

带噪观测、时间不确定与反馈下的主动辨识。 Evidence selection under noisy observations, uncertain timing and feedback.

- **Paper / 论文：** [中文版 PDF](07_Identification_zh.pdf) · [英文版 PDF](07_Identification_en.pdf)
- **Engineering & verification / 工程与复现：** [精度与取证核验](../../reproducibility/repro_06_lowbit_eval_and_forensics.py)
- **Formal proofs / 形式化证明：** [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L34-L37)

### Engineering and deployment / 工程与部署

<a name="paper-t1"></a>

#### T1 · ATLAS：编程语言与编译器 / ATLAS: language and compiler

条件干预的语言、编译器与运行接口。 Language, compiler and runtime interfaces for conditional interventions.

- **Paper / 论文：** [中文版 PDF](T1_ATLAS_zh.pdf) · [英文版 PDF](T1_ATLAS_en.pdf)
- **Engineering & verification / 工程与复现：** [ATLAS_Lang](../../engineering/ATLAS_Lang/README.md) · [编译与执行核验](../../reproducibility/repro_05_atlas_compiler_and_seq_emit.py)
- **Formal proofs / 形式化证明：** [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L38)

<a name="paper-t2"></a>

#### T2 · 模型编辑在部署后何时仍然有效？ / When does a model edit survive deployment?

部署精度、低比特验证与证据核验。 Numerical precision, deployment and evidence checks.

- **Paper / 论文：** [中文版 PDF](T2_Precision_zh.pdf) · [英文版 PDF](T2_Precision_en.pdf)
- **Engineering & verification / 工程与复现：** [Basalt-ATLAS](../../engineering/Basalt-ATLAS/README.md) · [精度与取证核验](../../reproducibility/repro_06_lowbit_eval_and_forensics.py)
- **Formal proofs / 形式化证明：** [相关 Lean 结果（03.4）](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L26)；无独立条目

## Proofs and reproduction

[Theorem-to-Lean index / 定理与 Lean 源码索引](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md) · [Bundled proof suite / 仓库内核验套件](../../formal_lean4/README.md) · [Reproduction guide / 复现指南](../../REPRODUCIBILITY_GUIDE.md) · [SHA-256](SHA256SUMS.txt)

## Flow artwork integrated · 正文插图融合

[Before/after 01–04](visual-preview/flow-before-after-1.png) · [Before/after 05–07](visual-preview/flow-before-after-2.png)

Seven research papers now include a revised schematic inset in each language. Only the artwork changes; body text, captions, links, numerical plots and pagination were checked against the prior edition. Technical reports T1 and T2 are unchanged.

七篇正文的中英文版本均已合入精修示意插画。正文、图注、链接、数据图和页数均保留；两份技术报告未改。
