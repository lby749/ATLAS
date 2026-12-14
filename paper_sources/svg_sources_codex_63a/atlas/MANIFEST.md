# ATLAS 主论文双语图件

2026-12-13 · 可编辑矢量源图、单页矢量 PDF 与两倍分辨率 PNG。图 1、2 画布 1440 × 780，图 6 为 1440 × 820。

| 图 | 语言 | 源图 | 排版 | 预览 | 文字对象 |
|---|---|---|---|---|---:|
| 1 · 总览与两条降本路径 | EN | [SVG](fig1_atlas_overview_en.svg) | [PDF](fig1_atlas_overview_en.pdf) | [PNG](fig1_atlas_overview_en.png) | 100 |
| 1 · 总览与两条降本路径 | ZH | [SVG](fig1_atlas_overview_zh.svg) | [PDF](fig1_atlas_overview_zh.pdf) | [PNG](fig1_atlas_overview_zh.png) | 100 |
| 2 · 径向遮蔽与拉回 | EN | [SVG](fig2_atlas_singularity_en.svg) | [PDF](fig2_atlas_singularity_en.pdf) | [PNG](fig2_atlas_singularity_en.png) | 92 |
| 2 · 径向遮蔽与拉回 | ZH | [SVG](fig2_atlas_singularity_zh.svg) | [PDF](fig2_atlas_singularity_zh.pdf) | [PNG](fig2_atlas_singularity_zh.png) | 92 |
| 6 · 架构与实测轨迹 | EN | [SVG](fig6_atlas_architecture_en.svg) | [PDF](fig6_atlas_architecture_en.pdf) | [PNG](fig6_atlas_architecture_en.png) | 171 |
| 6 · 架构与实测轨迹 | ZH | [SVG](fig6_atlas_architecture_zh.svg) | [PDF](fig6_atlas_architecture_zh.pdf) | [PNG](fig6_atlas_architecture_zh.png) | 171 |

## 数据与读图说明

图 1、6 的 L25:E#224 曲线取自[原始矩阵](../../../V12_7_Decompiled_Capability_Tuning/outputs/figures/cot_3d_landscape_data.mat)的 DT_G 和 e224_mean，逐点绘出 −96 至 +48 共 145 点。Δt 为相对闭合位置的词元偏移。−6 至 +1 的峰值 0.517594771 除以 +8 至 +23 的均值 0.000668906，原精度复算为 773.79318 倍。[五次划分的样本外 AUROC](../../../V12_7_Decompiled_Capability_Tuning/v12_8_63a_review_and_ore_mining/exp2_3d_landscape_oos/exp2_3d_landscape_oos_permutation_receipt.json) 为 0.9937，衡量闭合前后阶段区分。

图 1 的蓝灰和青绿色成对条形分别表示基线与干预。60% 指盲评持平时训练步数的降幅。图 2 球面六点由六阶 Gauss–Legendre 节点映射到圆弧，径向零空间对应 ε = 0。64 个单元占整个 4B 模型 294,912 个 MLP 单元的 0.022%。深度图用颜色标出层位和冻结范围，矩阵色块表示结构。

图 6 的四行示例已用[本地编译器](../../../ATLAS_Lang/atlas_lang/compiler.py)静态编译。依照[语言定义](../../../ATLAS_Lang/README.md)，STATE_FILTER 归 L5，虚线表示与 L7 的配合。G4 核对正交声明，G5 数值证书检查 m > F，半量化步长为图示条件，G6 另查组合与跨层冲突。API 出口只投影可表达的字段。

轨迹 A 的 805,830,656 是 L25 模块改写前后保持不变的元素总数，着色区域示意四个改写单元。轨迹 B 上方为[样本 1 的真实词元](../../../V12_7_Decompiled_Capability_Tuning/v12_8_codex_62a_capability/round5_runs/round5_gpu_clean/1/commit.json)，下方每格代表一个样本。[32 条配对记录](../../../V12_7_Decompiled_Capability_Tuning/v12_8_codex_62a_capability/round5_runs/round5_gpu_clean/paired.json)中，16 条目标在两版索引写出均正确，两版标量均失败，另 16 条旁观样本七臂逐比特一致。

## 验收与回滚

使用 Chrome 158.0.8127.108 和 Playwright。逐张目检 PNG，核对全部 726 个 text 元素的 getBoundingClientRect()，文字框相交 0，越界 0。六份 PDF 均为单页，图像对象、缺字和禁用词命中均为 0。PNG 分别为 2880 × 1560 和 2880 × 1640。

[回滚脚本](Rollback-ATLAS.ps1)按哈希核对后将本批 18 个图件和清单移入同目录时间戳归档，保留其他文件。
