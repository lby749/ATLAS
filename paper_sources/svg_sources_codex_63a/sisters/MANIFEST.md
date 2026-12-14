# 姊妹篇 1、3、4 双语矢量图 · Bilingual scientific plates

2026-12-13 · 3 张图，6 个语言版本，18 个图件。独立交付，原稿与旧图保留原状。

| 论文图号 | 语言 | 矢量源图 | 单页矢量版 | 两倍预览 | 文本数 | 碰撞 | 越界 | PDF 位图 |
|---|---|---|---|---|---:|---:|---:|---:|
| S1 · Fig. 1 | EN | [SVG](fig1_s1_rmsnorm_dit_en.svg) | [PDF](fig1_s1_rmsnorm_dit_en.pdf) | [PNG](fig1_s1_rmsnorm_dit_en.png) | 78 | 0 | 0 | 0 |
| S1 · Fig. 1 | ZH | [SVG](fig1_s1_rmsnorm_dit_zh.svg) | [PDF](fig1_s1_rmsnorm_dit_zh.pdf) | [PNG](fig1_s1_rmsnorm_dit_zh.png) | 78 | 0 | 0 | 0 |
| S3 · Fig. 1 | EN | [SVG](fig1_s3_cot_physics_en.svg) | [PDF](fig1_s3_cot_physics_en.pdf) | [PNG](fig1_s3_cot_physics_en.png) | 75 | 0 | 0 | 0 |
| S3 · Fig. 1 | ZH | [SVG](fig1_s3_cot_physics_zh.svg) | [PDF](fig1_s3_cot_physics_zh.pdf) | [PNG](fig1_s3_cot_physics_zh.png) | 75 | 0 | 0 | 0 |
| S4 · Fig. 6 | EN | [SVG](fig6_s4_forging_seq_en.svg) | [PDF](fig6_s4_forging_seq_en.pdf) | [PNG](fig6_s4_forging_seq_en.png) | 106 | 0 | 0 | 0 |
| S4 · Fig. 6 | ZH | [SVG](fig6_s4_forging_seq_zh.svg) | [PDF](fig6_s4_forging_seq_zh.pdf) | [PNG](fig6_s4_forging_seq_zh.png) | 106 | 0 | 0 | 0 |

## 核验记录

- Chrome 158.0.8127.108 无头导出。画布 1440 × 720，白底，字号 14–22 px。源图中的文字、上下标、路径、矩阵单元与数据曲线均可编辑。屏幕导出为 2880 × 1440 像素 PNG。六张成图均已逐张目视复核。
- 独立文档与打印版分别在字体就绪后执行 getBoundingClientRect()。逐图计算 518 个 text 对象的 22,686 对同图外接矩形交集。另核对 tspan、路径、圆、椭圆、矩形与描边的画布边界。两轮结果一致，碰撞与越界均为 0。图面禁词和中英文感叹号命中均为 0。
- 每份 PDF 为 1080 × 540 pt 单页，使用无损压缩。逐页检查图像实例、资源和对象字典，六份均无位图。嵌入字体保留可提取文本。逐文件 SHA-256、字体、矢量路径数、曲线回读误差见 [checks.json](source/checks.json)。
- Visual review covered both languages of every figure. All six single-page PDFs contain embedded fonts and zero bitmap objects. The source text remains editable. The manuscripts still point to their previous assets.

## 数据与图意

### S1 · RMSNorm, DiT and residual streams

[姊妹篇 1 原稿](../../sister1_rmsnorm_dit_bilingual/sister1_en.tex) · [旧版机制图](../../sister1_rmsnorm_dit_bilingual/figures/fig1_s1_mech.pdf) · [定稿几何参照](../atlas/fig2_atlas_singularity_zh.svg)

球面弧线按六点 Gauss–Legendre 角度节点绘制。216/216 对应受控比较。沿用指定图注及旧版机制图的一阶归因误差峰值 152.78×。原稿正文另把 152.78 记为 TTS 23 通道子集的幅度比 ρ。两处定义不同，图面的误差倍数取自旧图，未由正文的幅度比换算。

两条像素比例柱共用 0–40% 量程。盲评按同一冷启动对比 120 步和 300 步。尾层冻结为实验设置。四流对照是单流与全窗口四流的人工复核拒答计数，未设定流数阈值。

### S3 · State occupancy, closure wave and control

[姊妹篇 3 原稿](../../sister3_cot_stat_physics_bilingual/sister3_en.tex) · [原始数据](../../../V12_7_Decompiled_Capability_Tuning/outputs/figures/cot_3d_landscape_data.mat)

鞍点曲面、三条状态轨迹和推力势垒均为示意，鞍点置换检验 p = 0.268。专家接力表示按深度排列的时序。L39 闭合更替率及分类 AUROC 分别列示，Hard100 与 ZC60 的柱长按 0–100% 正确率绘制。

路径组 #e224-mean 使用 DT_G 的首行和 e224_mean 全部 145 项，按 −96 至 +48 词元原序折线连接，无平滑、插值或抽点。坐标映射为 x = 669 + 3.1 × (Δt + 96)，y = 277 − 326 × 平均路由权重。峰值 0.5175947709517046 位于 Δt = −1。两版从路径坐标反算的最大绝对误差均为 1.63 × 10⁻¹⁵。773.79× 采用原稿的峰值与后段均值之比。

### S4 · Weight forging and indexed emission

[姊妹篇 4 原稿](../../sister4_atlas_language_forging_bilingual/sister4_en.tex) · [定稿架构参照](../atlas/fig6_atlas_architecture_zh.svg) · [定稿版式参照](../mental_stamp/fig1_ms_overview_zh.svg)

权重网格及舍入阶梯为操作示意。805,830,656 指审计分配中的元素总数，新增参数槽为 0。A1 与 B5 按各自分母列示。运行时对照仅替换表中第 4 个词元编号，23 改为 16。索引与静态标量对比使用同一批 16 条提示。七组实验另核对 16 条旁观样本的词元编号与长度。

## 复现与回滚

- [生成及验证脚本](source/generate.py) 复用了 [既有参考图的基础绘图和验证代码](../mental_stamp/source/generate.py)。在本目录运行 python -X utf8 source/generate.py 会重新生成六组文件与核验记录。依赖本机 Chrome、Playwright、PyMuPDF、Pillow、NumPy、SciPy、ContourPy，以及相应字体与原始数据。
- [回滚脚本](source/Rollback.ps1) 先核对全部 18 个图件的 SHA-256，再将它们移入本目录内按时间命名的归档文件夹。任一图件变更时停止，保留手工编辑。脚本已用隔离副本验证。原稿、历史图件、清单和生成脚本均保留。
