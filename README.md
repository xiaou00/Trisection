# Trisection：尺规三等分角的不可能性

本项目以 Lean 4 / Mathlib 形式化证明：**60° 角不能用尺规三等分，因此不存在适用于任意角的尺规三等分法。**

这里讨论的是“三等分角”，而不是“把三角形面积三等分”。也不是说每个角都不能三等分，例如 90° 可以三等分为 30°。原项目 `Trisection/plan.md` 中的思路正是以 60° 为反例。

## 基础定义

平面采用笛卡尔坐标，点是 `Point := ℝ × ℝ`。初始点为原点 `O = (0,0)` 和单位点 `I = (1,0)`。

- `Line`：参数直线 `P + t v`。直尺连接已有的两个不同点，方向为它们的坐标差。
- `Circle`：圆心 `C` 与半径平方 `r²`，圆方程是 `(x-Cₓ)² + (y-Cᵧ)² = r²`。
- `LineAvailable`：直线由已有的两个不同点确定。
- `CircleAvailable`：圆心为已有点，半径为已有两点之间的距离。这个模型允许搬移线段长度。
- `Intersection`：两直线、直线与圆、两圆的交点。排除平行直线及同心圆，不允许从重合曲线上任意选点作为新信息。
- `ConstructionFrom seed S`：从 `seed` 出发，每步添加一个这样的交点，有限次得到 `S`。归纳定义保证步骤有限；若初始集有限，结果也有限。
- `Constructible p`：从 `O,I` 出发存在一个包含 `p` 的有限作图过程。
- `ConstructibleNumber x`：点 `(x,0)` 可作。

角以弧度表示，顶点为原点、始边为正 x 轴。`unitPoint θ = (cos θ, sin θ)` 表示终边上的单位点。

`Trisectible θ` 的含义是：已经给定 `O,I,unitPoint θ` 后，能作出 `θ/3` 射线上的一个非原点点。输出点可以离原点任意远；证明中的 `normalize_ray` 再将该射线与单位圆求交，得到 `unitPoint (θ/3)`。

## 与域扩张的联系

`IntermediateField ℚ ℝ` 是包含有理数域的实数子域。若所有已有点的坐标属于域 `K`：

1. **直线与直线**：求解二元一次方程，只需四则运算，交点仍在 `K²`。
2. **直线与圆**：把 `P+t v` 代入圆方程，得到关于 `t` 的二次方程。其二次项系数为 `vₓ² + vᵧ² ≠ 0`，全部系数属于 `K`，交点坐标属于 `K(t)`。
3. **圆与圆**：两圆方程相减消去平方项，得到根轴的直线方程，再归约到上一种情况。

`QuadraticTower K` 表示从 ℚ 出发，有限次添加次数至多为 2 的非零多项式的实根，最终得到 `K`。添加根 `t` 时，其最小多项式整除该多项式，所以

```text
[K(t) : K] = deg(minpoly K t) ∈ {1,2}.
```

由塔式公式，总次数 `[K:ℚ] = 2ⁿ`。几何与代数的桥梁 `Construction.coordinates` 通过对作图步骤归纳，证明**同一次作图中所有点的坐标同时属于某个这样的 K**。

这里证明的是不可能性所需的必要条件，没有把“可作”直接定义成域论条件，也不把“次数是 2 的幂”误作可作性的充分条件。

## 最后的三次障碍

两个单位圆分别以 `O,I` 为圆心，其上方交点为 `(1/2, √3/2)`。因此 60° 本身可作，给定它并没有提供不可作的初始信息。

假设它可以三等分，则通过归一化可得到 `(cos20°, sin20°)`。它的横坐标以及 `t = 2 cos20°` 必须属于上述某个域 `K`。三倍角公式给出

```text
cos60° = 4 cos³20° - 3 cos20° = 1/2,
t³ - 3t - 1 = 0.
```

首一多项式 `p(X) = X³ - 3X - 1` 模 2 化为 `X³ + X + 1`。它在二元域的两个元素 0、1 上都非零；三次多项式无根便不可约。先把不可约性提升到 ℤ，再用高斯引理提升到 ℚ，得到 `p` 是 `t` 的最小多项式。

因此 `[ℚ(t):ℚ] = 3`。由于 `ℚ(t) ⊆ K`，塔式公式要求 `3 ∣ [K:ℚ] = 2ⁿ`，矛盾。这正是原有 `cubic_obstruction` 引理所表达的障碍。

## 文件与主要定理

| 文件 | 内容 |
| --- | --- |
| [Algebra.lean](Trisection/Algebra.lean) | 二次扩张塔、三次障碍、多项式不可约性与三倍角公式 |
| [Euc.lean](Trisection/Euc.lean) | 点、直线、圆、有限作图及 `Construction.coordinates` |
| [Trisection/Trisection.lean](Trisection/Trisection.lean) | 角与射线的定义、60° 的构造和最终不可能性证明 |
| [Trisection.lean](Trisection.lean) | 项目统一导入入口 |

模块依赖为 `Algebra → Euc → Trisection.Trisection → Trisection`，共 4 个 Lean 文件。

最终结论：

```lean
Trisection.sixty_degrees_not_trisectible :
  ¬ Trisection.Trisectible (Real.pi / 3)

Trisection.not_all_angles_trisectible :
  ¬ (∀ θ : ℝ, 0 < θ → θ < Real.pi →
    Trisection.ConstructibleAngle θ → Trisection.Trisectible θ)
```

## 检查证明

使用 `lean-toolchain` 和 `lake-manifest.json` 固定的工具链与依赖运行：

```sh
lake build
```

在其他 Lean 文件中使用 `import Trisection` 即可导入全部定义和定理。证明没有使用 `sorry`、`admit` 或新增公理。
