# 猜想 28 的 Lean 4 证明

Huang、Kashyap、Vontobel 的 [原论文第 11 页](https://arxiv.org/pdf/2306.02280#page=11) 讨论独立均匀排列提升。这里的编号和双边因子图论文中的同号猜想无关。

## English overview

This directory contains a Lean 4 proof of [Conjecture 28 of Huang, Kashyap and Vontobel](https://arxiv.org/pdf/2306.02280#page=11). For a nonnegative square matrix $A$, write $F_m(A)$ for the expected permanent of the uniform permutation lift of degree $m$. For positive integers $r,s$ the main result is

$$F_{r+s}(A) \le F_r(A) F_s(A).$$

The proof establishes the inequality coefficient by coefficient. The ratio formulation requires a positive denominator. [The theorem statements](HKV28/Conjecture28.lean) use the definition by uniform averaging in [Lifts.lean](HKV28/Lifts.lean). All 46 project modules have been compiled and replayed with the Lean kernel. The [axiom report](logs/axioms.log) lists the standard Lean axioms for each main result.

Run the commands in the verification section below from this directory. Lean and Mathlib versions are pinned. The Lean project treats the Bethe permanent conjecture only.

## 从哪里读起

直接打开 [HKV28/Conjecture28.lean](HKV28/Conjecture28.lean) 即可查看主定理的完整陈述。所有结论放在 HKV 命名空间。

| Lean 定理 | 数学含义 |
| --- | --- |
| HKV.coefficientwise | 任意 $n$、$r,s$ 及行列和都是 $r+s$ 的非负整数表 $C$，有 $[A^C]F_{r+s}\le [A^C]F_rF_s$。 |
| HKV.conjecture28 | 对所有非负实方阵，$F_{r+s}(A)\le F_r(A)F_s(A)$。该式也覆盖两边为零的情形。 |
| HKV.conjecture28_powers | 以正整数次根定义各阶 Bethe 永久量，代回原文幂次。 |
| HKV.conjecture28_ratio | 分母正时，原文的商至少为 $1$。 |
| HKV.conjecture28_on_support | 如果正支撑有一个完美匹配，则分母正且商式成立。 |
| HKV.grouped | 给出带整组计数、相容有理频率和精确权重校准的分组模型下界。 |

**原始量的核对。** HKV28/Lifts.lean 中的 blockLift 在每个矩阵元的位置放置该元素乘以一个排列矩阵。Dials 枚举所有独立排列的选择，包括零矩阵元对应的选择。F 是 Mathlib 的 Matrix.permanent 在这些选择上的算术平均。expansion 和 expand_product 从该定义导出单个多项式及乘积的有限和，coeff 是阶乘公式，conv 是两张表逐格相加后的卷积。系数定理采用这种显式的单项式展开，没有以系数公式代替原始均值的定义。

**验证范围。** 这是全称定理。输入维数、正整数分拆和表的支撑均无有限枚举上限。相乘形式还允许某个分拆数为零。商式显式要求分母为正，因而不会将实数域中除以零的约定混入原猜想。工程验证了证明所需要的校准形式，没有声称形式化中文和英文稿中的每一个附加结论。严格增益、等号分类、一般熵变分公式和其他论文的猜想需分别判断。

## 复核

工程使用 Lean 4.33.1，Mathlib 的提交号为 0df444a360eaa60ab8c11dca51a86af692955474。版本由 lean-toolchain、lakefile.toml 和 lake-manifest.json 共同指定。安装 Elan 后，在工程根目录（从 Math 仓库进入 Conjecture28 子目录）执行下列命令。首次执行需要工具链、依赖和 Mathlib 缓存，下载耗时视网络情况而定。

~~~sh
lake exe cache get
lake build HKV28
lake env lean HKV28/Conjecture28.lean
lake env leanchecker -v HKV28
~~~

也可在资源充足的机器上从空环境重放所有传递依赖。

~~~sh
lake env leanchecker --fresh -v HKV28
~~~

用低并发运行重放可以降低内存消耗。在 Bash 中可于命令前设置环境变量 LEAN_NUM_THREADS=1。目录内的 SHA256SUMS 供比对解压内容。

## 本次验证记录

- 从没有本工程编译产物的目录开始，用 Lake 构建 HKV28。复用了与版本锁一致的本机 Mathlib 及其依赖缓存，以本地路径覆盖下载。构建记录位于 logs/lake-build.log。六条提示均为 Lean 自动引入了未使用的局部类型类变量。
- 单独编译主文件后，六个定理的公理依赖均只有 propext、Classical.choice 和 Quot.sound，原始输出见 logs/axioms.log。工程无占位证明和项目自定义公理。
- 在与 Lake 构建分开的编译目录中，按 modules.txt 的顺序编译同一份源码。使用 Lean 自带的 leanchecker 逐模块重放了全部 46 个模块，日志在 logs/replay.log。
- 还从空环境重放了根模块及其传递依赖，结果在 logs/fresh.log。
- 内核重放复查声明的类型正确性，使用的仍是 Lean 自己的内核。数学定义与原问题的对应需要读者核对。这里不作同行评审或学术优先权声明。

## 证明路线

1. **计数与归一化。** Counts、Lifts、Edge、Quota、Profiles、Normalize 将给定系数比写成一个分组模型的配分函数。Network 和 Inputs 定义模型、两种非消失条件与校准条件。Polar、Closure、StarStable 证明所需非消失性。
2. **软约束与一次交换。** Bits 到 ContractAll 处理布尔极化和收缩。Pin、Rayleigh、KernelTP 给出二阶子式的符号。Cover、Trace、Double 证明交换一个整组的两层连接不会增加配分函数。
3. **多处交换和局部比较。** KernelPoly、Scores、SchwarzIter 把对数导数的局部误差按半径指数压低。Walk、Balls、Chart、Region、Local、Switch 给出覆盖图上的比较。在 Packing、Potential、Improve 中，以短路径见证的计数作为下降量，得到例外位置稀少且每层对数可控的覆盖。
4. **相反方向的构造。** Types、Frequencies、Conditional 进行精确的频数计数。Exchange、Surgery、Many 用可逆交换排除短路径集中的可能。证明采用有限阶乘估计，不依赖数值抽样。
5. **合并。** Endpoints、MeanSlope、Pressure 控制两种覆盖的每层对数差。Grouped 中先令覆盖层数增大，再让软参数趋于硬约束端点。Conjecture28 将所得下界应用于系数比，并回到原猜想。
