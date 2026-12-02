# Dihedral symmetry of square-lattice self-avoiding walks with axial and diagonal steps

[English paper](pdf/paper.pdf) · [中文研究报告](pdf/report-zh.pdf) · [原问题](https://mathoverflow.net/questions/52886/self-avoiding-walk-with-next-nearest-neighbors) · [官方投稿](https://github.com/lefttosolve2/open-math-agents/pull/172361)

固定起点并保留单体的先后顺序。令 $C_{a,b}$ 表示由 $a$ 个轴向步和 $b$ 个对角步组成的顶点自回避游走总数，$U_{a,b}$ 表示按照正方形的旋转、反射归并后的形状数。两个对角步在半整数点相交时依然允许，因为未重复访问格点。

| 步数 | 计数公式 |
|---|---|
| 空游走 | $C_{0,0}=U_{0,0}=1$ |
| 非空且只用一种步型 | $8U_{a,b}=C_{a,b}+4$ |
| 两种步型均出现 | $8U_{a,b}=C_{a,b}$ |

任何固定一条有序游走的正方形对称都逐点固定它经过的格点。非恒等旋转只固定原点，反射则要求游走始终位于同一条反射轴。沿轴的游走只要反向就会重访上一个格点，因此只能一直向前。每一种纯步型都有四条这样的直线游走。对八个对称逐个计算固定点，求和后除以八即得上述公式。

两个计数在 Lean 中分别由枚举有序游走和在等价类中选取首个代表定义。主定理将二者关联。论文另给长度至七的独立枚举。下面的命令适用于 Lean 4.33.1，在本目录运行。

```powershell
lean -o Geometry.olean Geometry.lean
$env:LEAN_PATH = (Get-Location).Path
lean OrbitCounting.lean
python enumerate_walks.py
```

数学结论对应 2011 年的 MathOverflow 问题。Klotz 的论文 §2.3 明确记载混合步型计数中的对称性问题。Oitmaa 的文献可用于核对未归并计数。报告记录了文献来源及查新范围。[Klotz 学位论文](https://central.bac-lac.gc.ca/.item?app=Library&id=MR83983&oclc_number=1019465170&op=pdf) · [Oitmaa 原文](https://doi.org/10.1088/0305-4470/13/7/005)

2026 年 12 月 2 日已完成 Lean 内核验证并送交 Left to Solve。官方题面和证明在 `statements`、`proofs` 目录。投稿合并和题库计分状态可从公开回执查询。[Lean 核验记录](kernel-audit.txt) · [Left to Solve 题页](https://lefttosolve.com/p/mo-52886)
