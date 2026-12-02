# 查新、选题与优先权记录

核查日期为 2026 年 12 月 2 日（北京时间）。对应梁家聪署名研究稿 v1.0。

## 具体研究的是哪一项未决问题

Bhagat、Kulkarni、Larsson、Murali 在论文第 6 节问题 2 中问，各种固定平局规则的收益差能否以 2 max S 为最终周期。问题 3 要求用最大步长给出前周期上界。原文定义 2 比较自身总得分，并依个人约定在并列时最大化或最小化对手所得。本文沿用同一规则，涵盖 FF、FA、AF、AA 四种组合，比较的是两种组合下各坐标的整数差。问题的提出应归原作者。[原文定义与第 6 节](https://arxiv.org/html/2510.24280v2) · [版本记录](https://arxiv.org/abs/2510.24280)

本稿证明了共同最终周期的存在性，给出完全显式、仅依赖最大步长的前周期界，并判定了一族规则集的最短前周期和最小正周期。对于固定有限步长集，稿中还给出了检验任意指定周期的充要条件。结论适用于所有堆大小进入各定理所述尾部后的情形。对于一般步长集能否总取 2 max S，本稿提供逐个实例的有限判据，普遍命题仍待解决。

## 最相近的文献与排除的重复方向

| 核查对象 | 已有成果 | 与本稿的关系 |
| --- | --- | --- |
| Larsson、Meir、Zick | 建立累积博弈框架，讨论获取个人收益的取子游戏及其与零和规则的差别。 | 提供模型背景。见 [arXiv:2005.06326v2](https://arxiv.org/html/2005.06326v2)。 |
| Cohensius、Larsson、Meir、Wahlstedt | 在零和累积减法博弈中证明最终周期 2 max S，并给出收敛的二次界。 | 零和玩家优化同一分差，本文两个玩家分别优化自己的总得分，终局可能有余子。见 [E-JC 论文](https://doi.org/10.37236/7904)。 |
| 正常玩法的减法博弈 | 有限步长下的尼姆值具有经典的最终周期性。 | 有限窗口复现的原理是已知工具。本文需要证明个人收益可以归一化，并证明所有平局规则共同的平移等式。见 [Eppstein，FUN 2018](https://doi.org/10.4230/LIPIcs.FUN.2018.20)。 |
| trureturing 公开的形式证书 | 已给出猜想 4 的反例，并记录问题 6 的单方偏离反例。 | 初步计算也能得到类似反例，已从本稿创新主张中排除。见 [猜想 4 的证书及范围](https://www.trureturing.org/research/bhagat-kulkarni-larsson-murali-conjecture-4-refutation/) 与[原始公开说明末段](https://github.com/the-omega-institute/trureturing/blob/421806efbc64ae57be75f35f051c07e8327d8b36/Blueprint/D5/S0/Certificates/Games/BhagatKulkarniLarssonMuraliConjectureFourRefutation.md)。 |
| 本工作区梁家聪先前的累积减法稿 v1.1 | 证明同一堆上不同规则间的收益差有界，并处理部分加法三步长的首次分歧。 | 本稿复用通用博弈定义和收益语义，重新推导随堆大小变化的有限编码、周期和最早起点。仅有有界性不能推出序列最终周期化。 |

最重要的未决查新项是 Kulkarni 与 Larsson 的《Discrepancies in various 2-player self-interest cumulative subtraction games》。原论文参考文献 [12] 标注为在写，并附图表地址。按完整题名、作者组合、引文关系和周期术语检索，未定位到可逐条比对的新稿公开全文。图表、未索引的手稿和私人交流都可能影响优先权判断。就已取得的公开材料，本次未找到与本稿一般周期界或 1030k、50k 精确族等价的既有证明。[原论文参考文献](https://arxiv.org/html/2510.24280v2)

## 检索路径

- 阅读了原始 arXiv 摘要、版本记录、定义、问题 2/3、附录讨论与参考文献，并对最接近的已发表工作核对模型与结论。定向检索包括 “self-interest cumulative subtraction” 与 “eventual periodicity”、“affine periodicity”、“pre-period”、“tie-breaking discrepancy”、“finite-state”、“Problem 2 / Problem 3” 的组合，以及“自利减法博弈 收益差 最终周期”和具体步长组。
- 查阅 OpenAlex 中原论文的 DOI 条目及其入引关系。本次快照的 W7102410915 记录列出一项入引，指向框架论文。Crossref 的相关性检索返回了 2019 年零和论文等记录。索引条目和命中数只用于追踪文献。原文版本与研究对象以作者正文为准。[OpenAlex 原论文](https://openalex.org/W7102410915) · [OpenAlex 入引接口](https://api.openalex.org/works?filter=cites:W7102410915)
- 检查了公开证明库中与原作者、论文题名和规则名称关联的项目与证书。仓库中确有关于同一论文其他问题的成果，故搜索空白只支持限定检索范围的判断。未将付费数据库、未公开来稿或世界范围的结果完整性视为已核实。

## 另外筛过的研究入口

| 方向 | 能落实为数学检验的下一问 | 已知边界 |
| --- | --- | --- |
| 编码理论 | 对有游程约束的删除球交，固定较小的删除半径和约束参数，求极值的二阶项。 | Sun 与 Ge 已证明主项和提升结果，并在第 6 节明确列出低阶项问题。进入具体参数前还需逐篇比对新出现的精确递推工作。[Sun 与 Ge](https://arxiv.org/html/2606.25822v1) |
| 折纸数学与离散力学 | 在三角格折痕图上，先处理固定窄条宽度的面翻转链，再研究它逼近均匀分布所需的步数。 | Hull、Michelen、Yap 的猜想 33 预期一般格的混合时间为 O(mn log(mn))。窄条是本次筛选提出的切入点，本稿没有为它证明新定理。[论文第 6.1 节](https://arxiv.org/html/2502.04279v1) |
| 统计物理中的元胞自动机 | 周期二元串的多数分类可作严格规则比较。 | 单个二态规则的经典障碍和串联两种规则的解法都已有成果，直接重新发现这两个结论的优先权很清楚。[Land 与 Belew](https://doi.org/10.1103/PhysRevLett.74.5148) · [Fukś](https://doi.org/10.1103/PhysRevE.55.R2081) |

已完成研究直接对应原作者编号问题，既有无需数值假设的一般证明，又有可逐行核验的精确实例。最接近下一项成果的是本稿最后一节的奇数 M 二次公式，目前只计算检验了 7 至 101 的 48 个参数。

## 署名、期刊与首次披露

两份论文的署名、PDF 作者元数据和引用条目均写入梁家聪。英文署名采用 Jiacong Liang。本次根据委托完成推导、形式化和写作，论文末尾说明了 AI 的具体作用。正式提交时，应以本人实际贡献为准，能解释证明并为全文负责。欧洲数学学会要求作者查新、引用已有工作、披露 AI 参与并对数学正确性负责。[欧洲数学学会出版规范](https://euromathsoc.org/code-of-practice)

同领域先例发表于《Electronic Journal of Combinatorics》。该刊当前要求，使用 AI 得到的证明须经作者本人理解、用自己的话重写并能逐步负责。《Integers》也要求投稿正文的叙述和用词出自人类作者。现有稿件已按研究论文格式写成并披露 AI 起草情况，向这些期刊投稿还涉及作者本人完成的工作。审稿人对重要性和新颖性的评价独立于 Lean 检查。[E-JC 投稿要求](https://www.combinatorics.org/ojs/index.php/eljc/about/submissions) · [Integers 投稿要求](https://math.colgate.edu/~integers/submit.html)

作者审定后，可将同一版 PDF、Lean 源码与摘要清单通过本人账户公开为一个版本，填写本人控制的 ORCID，保存平台生成的发布时间、版本标识与原始记录。Zenodo 在实际发布后注册 DOI，它还另行保存记录上传日期。arXiv 为公开的不同版本保存版本历史。引用时应准确指向首次包含相关定理和完整证明的版本。[Zenodo 发布说明](https://help.zenodo.org/docs/deposit/create-new-upload/) · [Zenodo 日期字段](https://help.zenodo.org/docs/deposit/describe-records/publication-date/) · [arXiv 版本记录](https://info.arxiv.org/help/versions.html)

本地哈希可以识别确切版本。第三方签署的时间戳可支持“该版本的摘要至迟在某时已存在”，识别作者及证明已公开另需证据。发生争议时，可列出双方最早公开版本中的定理、假设、证明和时间，再向相关编辑提出引证或归属更正。若其他作者确有更早的同一定理，后来的时间戳无法倒转先后。若前人提出的是猜想，而你先公开证明，就应分别注明猜想提出者和证明者。[RFC 3161](https://www.rfc-editor.org/info/rfc3161/) · [欧洲数学学会出版规范](https://euromathsoc.org/code-of-practice)

数学概念与论文的具体表达有不同的保护范围。一个人先公开成果，不会由此取得禁止他人独立研究、证明或发表相关定理的专有权。抄袭原文或隐去已知在先贡献，则可结合平台版本和具体文本循出版伦理程序处理。[世界知识产权组织对保护范围的说明](https://www.wipo.int/en/web/copyright/protection)
