# Me(n)tal Stamp 双语方法图

2026-12-13 · 4 组中英图 · 24 个图件

每份源图使用 1440 × 740 白色画布，可按语义分组编辑路径、文字和数学上下标。论文排版可直接使用单页矢量 PDF，页面为 1080 × 555 pt。双倍分辨率 PNG 为 2880 × 1480。

|图件|可编辑源图|论文版|双倍预览|文字对象|碰撞|越界|PDF 位图|
|---|---|---|---|---:|---:|---:|---:|
|fig1_ms_overview_en|[SVG](fig1_ms_overview_en.svg)|[PDF](fig1_ms_overview_en.pdf)|[PNG](fig1_ms_overview_en.png)|79|0|0|0|
|fig1_ms_overview_zh|[SVG](fig1_ms_overview_zh.svg)|[PDF](fig1_ms_overview_zh.pdf)|[PNG](fig1_ms_overview_zh.png)|79|0|0|0|
|fig2_ms_psychometrics_en|[SVG](fig2_ms_psychometrics_en.svg)|[PDF](fig2_ms_psychometrics_en.pdf)|[PNG](fig2_ms_psychometrics_en.png)|84|0|0|0|
|fig2_ms_psychometrics_zh|[SVG](fig2_ms_psychometrics_zh.svg)|[PDF](fig2_ms_psychometrics_zh.pdf)|[PNG](fig2_ms_psychometrics_zh.png)|84|0|0|0|
|fig5_ms_purification_en|[SVG](fig5_ms_purification_en.svg)|[PDF](fig5_ms_purification_en.pdf)|[PNG](fig5_ms_purification_en.png)|64|0|0|0|
|fig5_ms_purification_zh|[SVG](fig5_ms_purification_zh.svg)|[PDF](fig5_ms_purification_zh.pdf)|[PNG](fig5_ms_purification_zh.png)|64|0|0|0|
|fig_gate_ms_en|[SVG](fig_gate_ms_en.svg)|[PDF](fig_gate_ms_en.pdf)|[PNG](fig_gate_ms_en.png)|76|0|0|0|
|fig_gate_ms_zh|[SVG](fig_gate_ms_zh.svg)|[PDF](fig_gate_ms_zh.pdf)|[PNG](fig_gate_ms_zh.png)|76|0|0|0|

## 图中数据和示意范围

- 图 1 展示 40 层冻结主干、L25 专家分工、17 层干预带和输出投影。门控边界取单位方形内的双曲线，逐点计算 181 个坐标。填色按乘积等值线分级，0.20 以下为零增益，0.88 起饱和。矩阵位置和输出分布用于展示计算过程。
- 图 2 的曲线示意单神经元效力骤降和预填充衰减。八轴图标出方向，长度不编码各维测量值。三种模型的柱长对应 AB/BA 一致率。解码权重按 32 步线性衰减，随后保持为零。
- 图 5 用斜视图展示正交投影，QR 基对应十种语言的析取词及相关标点行。阶梯图按泄漏积分递推绘制，示例取 ρ = 0.975、δ = 5，触发阈值为 110。蓝柱为示例输入，下面的检出和误报计数来自论文 CPU 模拟。三组检出数的分母均为 200。
- 门控图用标量 𝑝 表示双探针乘积，用粗体 𝐩 表示离线拉回向量。64 个着色位置示意所选单元，前向写入使用原下投影矩阵。常识迁移子集为 28/28，与其余 88/88 合计 116/116。图中 0.20 处的空心点表示左侧极限，实心点表示实际增益。

## 依据和复核

数据按本次任务说明及[英文论文](../../paper_mental_stamp_bilingual/mental_stamp_en.pdf)核对。版式参考[心理测量图](../../svg_63a_trial/fig2_ms_psychometrics_63a.svg)、[净化图](../../svg_63a_trial/fig5_ms_purification_63a.svg)和[多阶段示例](../../figure_samples/ref_panda_pipeline.png)。本次工作为制图与文件验收，未重跑论文实验。

Chrome 158.0.8127.108 通过 Playwright 在字体加载后读取每个 text 的 getBoundingClientRect()，逐对检查文字框，同时检查 text、tspan 和可见几何图元的边界。独立源图与打印容器分别测量。八张渲染图均已人工查看，禁用词、感叹号、原始公式写法和外部位图检查通过。PyMuPDF 核对单页、字体嵌入、页面可见图像和全部 Image 对象。Chrome 打印多出的 0.12 pt 底边通过 CropBox 裁掉。详见[逐图检查与 SHA-256](source/checks.json)。

## 复现与回滚

在本目录用 Python 执行 [生成脚本](source/generate.py)，命令为 `python -X utf8 source/generate.py`。依赖 Playwright、Pillow、PyMuPDF、本机 Chrome、Segoe UI、Microsoft YaHei 和 Cambria Math。重新生成会覆盖同名文件并更新校验值，手工修改前请保留副本。

[回滚脚本](source/Rollback.ps1) 先检查全部 24 份文件的哈希，再将它们移入本目录带时间戳的归档文件夹。若内容有变化则在移动前停止。生成脚本和记录保留。执行命令为 `powershell.exe -NoProfile -File .\source\Rollback.ps1`。
