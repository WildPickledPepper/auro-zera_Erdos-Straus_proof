# 埃尔德什–施特劳斯猜想：Lean 4 归约与部分结果

[English](README.md) · **简体中文**

本仓库用 Lean 4 核验等价归约、同余筛和因子证书，**尚未证明完整猜想**。

猜想问的是：对每个整数 $n \ge 2$，是否都存在正整数 $x,y,z$，使得

$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}.
$$

例如：

$$
\frac{4}{5} = \frac{1}{2} + \frac{1}{4} + \frac{1}{20}.
$$

## Lean 已核验的结果

| 结果 | [`auro-zera-proof.lean`](auro-zera-proof.lean) 中的定理 |
| --- | --- |
| 用有界条件精确判断一个素数是否避开 `RigidPrime` 定义所列的构造 | `rigidPrime_iff_bounded` |
| 将猜想等价归约为：对经过包含模 47 规则的筛选后仍剩余的素数，逐一找到 ED2 或带符号因子见证 | `erdos_242_iff_rigid_remaining_through47` |
| 核验一个具体素数：模 11 的双因子构造成功，而模 11 单因子检验与模 23 构造均失败 | `modulator11_separates_from_modulator23` |
| 证明例外整数的自然密度为零，且 `RigidPrime` 在全体素数中的相对 Abel 权重和相对调和权重都趋于零 | `exceptional_integer_density_zero`、`rigidPrimeAbelRelative_eventually_lt`、`rigidPrimeHarmonicRelative_eventually_lt` |

以上定理不依赖自定义公理 `good_divisor_exists`。文件中的两个完整猜想定理 `ErdosStraus_conjecture` 和 `ErdosStraus_conjecture'` 仍依赖该公理。**剩余素数的见证存在性仍待证明**：密度为零和有限范围验证都不能排除所有例外。

## 复现 Lean 校验

安装 Git 和 [Elan](https://github.com/leanprover/elan) 后，在用于存放两个仓库的目录中运行以下命令。配套项目将 Lean 和 Mathlib 都固定为 `v4.19.0`。

```sh
git clone https://github.com/WildPickledPepper/auro-zera_Erdos-Straus_proof.git
git clone https://github.com/whouxe82/es-lean-certification.git
git -C es-lean-certification checkout cfe58b45cf24a121fc5592247188bf5709fc1145
cd es-lean-certification/lean
lake exe cache get
lake env lean ../../auro-zera_Erdos-Straus_proof/auro-zera-proof.lean
```

文件末尾的 `#print axioms` 会列出相关定理所依赖的公理。在输出中搜索 `ErdosStraus.good_divisor_exists`，即可定位仍依赖这项假设的已列出定理。

## 文件导览

- [`auro-zera-proof.lean`](auro-zera-proof.lean)：主形式化文件及公理依赖检查。
- [`DyachenkoAudit.lean`](DyachenkoAudit.lean)：独立的 Lean 审计文件。
- [`erdos-straus-hard-prime-coverage-certificate.py`](erdos-straus-hard-prime-coverage-certificate.py)：用于探索同余构造与覆盖证书的搜索脚本。
- [`auro_zera_final.pdf`](auro_zera_final.pdf)：Obrian Mc Kenzie（Auro Zera）的原始手稿。

本仓库基于 [Auro Zera 上游项目](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof)。许可条款见 [LICENSE](LICENSE)（CC0 1.0）。
