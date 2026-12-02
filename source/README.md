# 自利减法博弈中平局规则所致收益差的最终周期性

梁家聪（Jiacong Liang）｜研究稿 v1.0｜2026 年 12 月 2 日

`paper-zh.pdf` 是中文论文，`paper-en.pdf` 是同一论文的英文版本。两份文件采用相同的定理编号和数据。附件包括 LaTeX 稿源、Lean 证明、计算证书与两套 Python 核验程序。引用信息见 `CITATION.bib`。本地稿件日期标识版本，公开时间以实际发布平台记录为准。

## 主要结果

设有限正步长集的最小值为 m、最大值为 M。每个人都优先最大化自己的总得分，平手时按事先选定的规则最大化或最小化对手得分。对四种固定组合，有共同的整数 a≥0、d>0，使每个组合在所有 h≥a 的两项收益从 h 到 h+2d 都各增加 d。并且 a+2d≤[m(M+2m−1)]^(4M)。因此所有逐坐标收益差都最终周期化。给定一个步长集与候选周期，还可用有限判据作出肯定或否定判断。

对于任意正整数 k 和步长 {2k,23k,25k}，双方友好与双方对抗之间的收益差，最早从 1030k 枚起循环，每个正的最终周期都是 50k 的倍数，50k 本身可以达到。对所有步长集都能取 2M 为周期的断言，以及最后一节针对任意奇数 M 的二次公式，仍是开放方向。

## 从源码验证

安装工程中 `lean-toolchain` 指定的 Lean 4.19.0，使用同一工具链的 Lake 和 Python 3.10 或更新版本。从解压目录运行

```sh
python reproduce.py
```

程序运行 `lake build`，用 `--trust=0` 检查主要结论的公理依赖，并核对论文公式与公开定理签名。随后以仅含 Init、Std 的环境重新调用 Lean 内核，重放项目所有安全、全定义的声明。最后运行两份 Python 核验。无需 mathlib 或 Python 第三方包。按精确版本复现时可对照 `verification.txt`。其中记录一次从单独目录、空构建缓存开始的执行结果。

| 论文内容 | 文件 | 核心声明 |
| --- | --- | --- |
| 原论文定义 2 的四种规则，逆向归纳与可达终局 | Discrepancy.lean | Subtraction.evaluate，Subtraction.evaluate_outcome，Subtraction.total_residue |
| 引理 2 及符号取值范围 | Periodicity.lean | PayoffPeriod.guarantees，PayoffPeriod.symbol_spec |
| 定理 1，共同平移周期及纯 M 上界 | Periodicity.lean | PayoffPeriod.propagate，PayoffPeriod.affine_period，PayoffPeriod.discrepancy_period，PayoffPeriod.max_only |
| 推论 3，检验任意指定周期 | Periodicity.lean | PayoffPeriod.period_test，PayoffPeriod.bounded_period_test |
| 定理 4 的基础实例、论文数表与两个最小性结论 | Examples.lean | PayoffPeriod.Example.printed_rows，tail_word，earliest，period_divides（后面三项同一命名空间） |
| 定理 4，所有正整数倍 | Family.lean | PayoffPeriod.Example.exact_family |
| 论文符号与主定理陈述的交叉检查 | Audit.lean | 化为明写的指数 4M 和步长列表 [2k,23k,25k] |

通用模型文件与本工作区先前的自利减法稿 v1.1 相同，SHA-256 为 `692a4d74cac4cfc5d2c32a1c220d70476590075ed7dde0d98504e6ffe4d29b2a`。新证明所在的三个文件为 `Periodicity.lean`、`Examples.lean`、`Family.lean`。`PayoffData.lean` 是候选证书。Lean 逐行核对该证书满足博弈的原始递推，递推的唯一性通过归纳证明。证书中每 32 行存为一个自然数，每行 24 比特，对应四种规则各 6 比特。

## 数值与排版

`check.py` 可从头生成数表、扫描步长 1 至 12 的全部 4095 个非空子集，并检验奇数 M 从 7 至 101 的计算规律。`audit.py` 显式区分两名玩家的身份，复核 4420 个具体收益对及若干缩放实例，并对小集合保留任意并列选择，核对引理 2。认定一般参数的全称结论以 Lean 定理为据。4095 个集合和 48 个奇数的枚举是 Python 结果。复算数据另存于 `arithmetic-checks.txt`。

用 Tectonic 或 XeLaTeX（后一种工具编译两次）分别编译 `paper-zh.tex`、`paper-en.tex`。它们共用 `manuscript.tex`。中文字体优先使用宋体、黑体和楷体，也支持 Fandol。不同字体或编译时刻会改变 PDF 的字节。

公开来源、期刊要求和优先权的可核验范围见 `research-record.zh.md`。`SHA256SUMS.txt` 可用于验证附件内容。私有时间戳申请材料及核对方法见 `priority/README.txt`。
