#set document(title: "两段间距整数装填的最优周期构型与周长空档", author: "梁家聪",
  keywords: ("整数装填", "禁距集", "循环图", "周期极值构型", "Lean 4"),
  date: none)
#let ink = rgb("#253334")
#let slate = rgb("#536464")
#let teal = rgb("#174e58")
#set page(paper: "a4", margin: (top: 23mm, bottom: 23mm, x: 26mm),
  header: context if counter(page).get().first() > 1 [
    #set text(size: 8.2pt, fill: slate)
    梁家聪 #h(1fr) 整数装填的最优周期构型与周长空档
    #v(1pt)#line(length: 100%, stroke: 0.4pt + rgb("#b9c5c3"))
  ],
  footer: context align(center, text(size: 8.8pt, fill: slate, counter(page).display())))
#set text(font: ("Cambria", "SimSun"), size: 12pt, lang: "zh", region: "CN", fill: ink)
#show math.equation: set text(font: "Cambria Math")
#set par(justify: true, leading: 0.86em, spacing: 0.88em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 0.9em, below: 0.55em)[
  #set text(font: ("Cambria", "Microsoft YaHei"), size: 15pt, weight: "bold", fill: ink)
  #counter(heading).display() #h(0.25em)#it.body
]
#let tag(s) = text(font: ("Cambria", "Microsoft YaHei"), weight: "bold", fill: teal, s)
#let code(s) = text(font: "Consolas", size: 8.5pt, s)
#let refn(n, dst) = link(dst)[［#n］]
#let ns = "https://doi.org/10.1002/jgt.23269"
#let davis = "https://itsdavis.com/solved-conjectures/results/nonmixed-gap-packing/proof/"
#let car = "https://doi.org/10.1016/j.disc.2016.05.018"
#let leanref = "https://lean-lang.org/doc/reference/latest/Axioms/"
#let parahead(s) = [#v(5pt, weak: false)#block(above: 0pt, below: 0pt)[#tag(s)]#v(4pt, weak: false)]

#align(center)[
  #text(font: "Microsoft YaHei", size: 20.5pt, weight: "bold")[两段间距整数装填的最优周期构型与周长空档]
  #v(3pt)
  #text(size: 13pt, style: "italic", fill: slate)[Periodic extremizers and gaps in admissible circumferences\
  for integer translate packings]
  #v(8pt)
  #text(font: "Microsoft YaHei", size: 12.5pt)[梁家聪]
  #v(2pt)
  #text(size: 9pt, fill: slate)[作者审阅稿 v1.1　·　2026 年 12 月 2 日]
]
#v(7pt)
#tag("摘要")　给定整数 $2 ≤ q < b$ 和 $m ≥ q-1$，取前 $b-q$ 个间距为 $1$、后 $m$ 个间距为 $b$ 的整数点集。记 $P=(m+2)b-q$。我们刻画了所有达到中心密度 $q slash P$ 的周期装填。其相邻间距恰为循环重复的 $b u_1-1,dots,b u_q-1$，其中各 $u_i$ 为正整数，和为 $m+2$。对于恰放 $q$ 块的圆环，若 $q≥3$，则最小可行周长为 $P$，第二小为 $P+b-1$，后者的装填在平移意义下唯一。若 $q=2$，每个不小于 $P$ 的整数周长均可行。证明利用短区间内剩余类的次序，并给出接近最优时偏离等号的窗口数上界。主定理及计数已在 Lean 4 中形式化。

#tag("关键词")　平移装填、整数禁距集、周期构型、循环图　　#tag("MSC 2020")　05B40，05C69，11B05

#block(inset: 0pt, above: 4pt, below: 0pt)[
  #set text(size: 10.8pt, lang: "en")
  *Abstract.* Consider an integer tile with $b-q$ successive unit gaps followed by $m$ gaps of length $b$, where $2≤q<b$ and $m≥q-1$. Set $P=(m+2)b-q$. We characterize every periodic packing of center density $q slash P$ by a positive composition of $m+2$ into $q$ parts. For $q≥3$, the two smallest circumferences admitting $q$ translates are $P$ and $P+b-1$. At the latter circumference the packing is unique up to translation. For $q=2$ every integer circumference from $P$ onward is feasible. A local residue-order argument bounds the number of strict windows in an $n$-center period of length $L$ by $q L-n P$. Lean 4 verifies the classification, the circumference results and the rooted count.
]

= 问题与已有结果

在整数直线上，若集合 $A$ 中不同中心 $x$ 给出的 $x+S$ 两两不交，就称 $A$ 为砖块 $S$ 的一个装填。整数距离图的独立集提供了等价表述。对有限禁距集，最优上密度可以由周期独立集达到。这个存在性结论允许寻找一个周期解，也留下了等号构型的分类问题。#refn(1,car)

Natalchenko 与 Sagdeev 研究前 $k$ 个间距为 $a$、后 $m$ 个间距为 $b$ 的点集，给出了密度下界和周期构造，并在 $k=1$ 或 $m=1$ 时证明了精确公式。Davis 于 2026 年 11 月公开的一份未同行评议证明给出了该族的一般密度公式及其实现。本文取 $a=1$，研究达到该密度的全部周期解，并确定固定砖块数时首两个可行周长。#refn(2,ns)#refn(3,davis)

具体地，令 $k=b-q$，将 $1-b$ 除以 $k+m+1$ 的商为 $-1$，余数为 $m+2-q in [1,m]$。文献［2］定理 2 在此给出的密度*下界*为 $(b-k) slash (k+(m+1)b)=q slash P$，并给出一个具有该密度的周期构造。本文引理 4 独立给出此参数范围内相应的上界。一个固定周长上还有多少种最优排列，以及增大几格后何时能够重新装入同样多的砖块，是本文讨论的两个有限问题。

#pagebreak()
= 模型与主要结论

以下参数均为整数，$2≤q<b$，$m≥q-1$。设 $k=b-q$，并记
$ S={0,1,dots,k} union {k+b,k+2b,dots,k+m b}, quad
  H=(m+1)b, quad P=H+k. $
周长 $L$ 的环指 $ZZ slash (L ZZ)$。环上放置 $n$ 块，要求每块的投影保留全部格点，且各块互不相交。等价地，其升序中心在整数直线上周期延拓为 $x_(i+n)=x_i+L$ 的装填。允许 $L$ 是最小周期的倍数。密度 $n slash L$ 始终指中心数占比。记 $g_i=x_(i+1)-x_i$。

#parahead("定理 1　最优周期构型")
任一有 $n≥1$ 个中心、周长为 $L$ 的周期装填均满足 $n P≤q L$。等号成立当且仅当存在正整数序列 $(u_i)$，使相邻间距满足
$ g_i=b u_i-1, quad u_(i+q)=u_i, quad u_i≥1, quad sum_(i=0)^(q-1) u_i=m+2. $
取一个中心为原点，在周长 $P$ 的环上恰有 $binom(m+1,q-1)$ 个这样的有根构型。若把平移视为等价，则有序分拆还须对循环移位取商。

#parahead("定理 2　最小与第二小可行周长")
固定中心数为 $q$。若 $q≥3$，则在 $1≤L<P+b$ 内，恰有 $P$ 和 $P+b-1$ 两个可行周长。在后一周长上，所有装填都与中心集
$ {0,b-1,2(b-1),dots,(q-1)(b-1)} $
平移等价。若 $q=2$，则恰好所有 $L≥P$ 可行。特别地，固定 $q≥3$ 和 $m≥q-1$ 而增加 $b$，两个首可行周长间缺少的整数个数 $b-2$ 可以任意大。

#parahead("一个七点砖块")
取 $q=3,b=6,m=3$，则 $S={0,1,2,3,9,15,21}$，$P=27$。周长 $27$ 时有两种平移类，间距分别为 $(5,5,17)$ 和 $(5,11,11)$。周长 $28$ 至 $31$ 均排不下三个中心。周长 $32$ 时仅余平移类 $(5,5,22)$。

#figure(image("rings.pdf", width: 94%), caption: [三个环装填。上方格点为 $0$，顺时针编号。外圈标出中心，同色点属于同一块，浅灰点为空位。下方列出中心的坐标。])

左图的中心 $0$ 和 $10$ 说明为何加长圆环会制造冲突。在周长 $28$ 的环上，两者的补弧长为 $18$，恰等于砖块内的差 $21-3$，于是两块共享同一格。定理 2 进一步排除了在这个周长上重新安排三个中心的可能。

#pagebreak()
= 局部次序与等号构型

$S$ 的正差恰为所有正数 $j b+r$，其中 $0≤j≤m$ 且 $0≤r≤k$。例如 $j≥1$ 时，$(k+j b)-(k-r)$ 给出所需差值。因此对 $0<d<H$，两中心相距 $d$ 合法，当且仅当 $d mod b$ 属于 $lr({k+1,dots,b-1})$。所有 $d≥H$ 均合法。特别地，每个中心间距至少为 $k+1$。

#parahead("引理 3　短区间内的剩余类次序")
若 $y_0<dots<y_(q-1)$ 是合法中心且 $y_(q-1)-y_0<H$，则 $y_i equiv y_0-i (mod b)$。事实上，令 $r_i=(y_0-y_i) mod b$。所有 $r_i$ 落在 $0,dots,q-1$，并且互异，因为短距离的剩余类 $0$ 被禁止。于是每个标签恰出现一次。若标签 $v+1$ 早于标签 $v$，这两个中心的正向距离模 $b$ 等于 $1$，而 $k≥1$ 排除了它。因此各标签严格按 $0,1,dots,q-1$ 的次序出现。□

#parahead("引理 4　任意连续 q 个间距的总长")
设 $W_i=x_(i+q)-x_i$。则 $W_i≥P$。若等号成立，窗口内的每个间距都满足 $g_j equiv -1 (mod b)$。

只需研究 $W_i≤P$。分别去掉最左或最右的一个间距，两段余下的跨度都至多为 $P-(k+1)=H-1$。各段包含 $q$ 个中心，引理 3 使所有 $q$ 个原间距都同余于 $-1$。故 $W_i equiv -q equiv k (mod b)$。这个剩余类在 $H$ 以下被禁止，而 $H$ 及以上具有该剩余类的最小整数就是 $H+k=P$。□

#parahead("定理 1 的证明")
在完整周期中对窗口求和，每个间距恰被计入 $q$ 次。因此
$ sum_(i=0)^(n-1) (W_i-P)=q L-n P. $
左边各项均为非负整数。这既给出密度界，也给出定量偏差界。任意完整周期中，满足 $W_i>P$ 的下标至多有 $q L-n P$ 个。等号 $n P=q L$ 迫使所有 $W_i=P$。相邻两窗相减给出 $g_(i+q)=g_i$。由引理 4 可写 $g_i=b u_i-1$，其中 $u_i$ 为正整数。求和即得 $sum u_i=m+2$。

反过来，重复任一满足条件的分拆。跨越 $1≤t<q$ 个间距的距离为 $b sum u_j-t$，其模 $b$ 余数为 $b-t>k$。跨越至少 $q$ 个间距的距离至少为 $P≥H$。这就验证了所有中心对的合法性。固定 $x_0=0$ 后，分拆与构型互相唯一确定。把 $m+2$ 个单位排成一行，在相邻单位之间的 $m+1$ 个位置挑出 $q-1$ 个切口，得到所述计数。□

引理 4 还说明任意连续 $P$ 个整数内至多有 $q$ 个中心。把长区间分成这样的整段与一个余段，可恢复非周期装填的上密度界 $q slash P$。周期构造达到此界，与已有密度公式相符。#refn(2,ns)#refn(3,davis)

取 $q=4,b=6,m=6$ 时，$P=44$。分拆 $(2,2,2,2)$ 给出的四个间距均为 $11$，其中心集合是 $11 ZZ$。这一最优装填的最小空间周期只有 $11$，而长度 $44$ 内恰有四个中心。定理 1 因而允许从任一完整周期判定等号。

#pagebreak()
= 周长空档的证明

对恰有 $q$ 个中心的环，$W_i=L$。引理 4 给出 $L≥P$，定理 1 给出 $L=P$ 的构造。现设 $L=P+e$，其中 $0<e<b$。相邻间距要么至多为 $b-1$，要么严格大于 $b+k$，因为整个整数段 $[b,b+k]$ 都是禁距。又有
$ q(b-1)<P=(m+2)b-q $
（由 $m+2>q$）。故至少一个间距大于 $b+k$，以下称这样的间距为长间距。

删去一个长间距后，余下 $q$ 个中心的跨度小于 $L-(b+k)=H+e-b<H$。由引理 3，其他每个间距都同余于 $-1$。若还存在第二个长间距，对它重复此论证，便得到全部间距均同余于 $-1$。这将迫使 $L equiv -q equiv P (mod b)$，与 $0<e<b$ 矛盾。因此长间距唯一，其余 $q-1$ 个间距既至多为 $b-1$ 又同余于 $-1$，故都等于 $b-1$。环上构型若存在，取长间距后的中心为 $0$ 就得到定理 2 的中心集。

#parahead("排除中间的周长")
设 $q≥3$ 且 $1≤e≤b-2$。取 $t=max(2,q-e)$，则 $2≤t≤q-1$。连续 $t$ 个普通间距构成一段长度 $t(b-1)$ 的弧，其补弧也是两个不同中心的正向距离，等于
$ d=L-t(b-1)=(m+2-t)b+(e-q+t). $
因为 $t≤q-1≤m$ 且 $t≥2$，有 $0≤m+2-t≤m$。余项等于 $max(0,e-q+2)$，介于 $0$ 与 $b-q=k$ 之间。于是 $d$ 是禁距，矛盾。

在图 1 的例子中，这个证明对四个被排除的周长都取 $t=2$。若三个中心可放入，两个普通间距必为 $5,5$，其补弧长度依次是 $18,19,20,21$。这四个数恰好构成砖块正差集合的最后一段。

#parahead("验证第二个可行周长")
取 $e=b-1$，在一个周期内放置 $0,b-1,dots,(q-1)(b-1)$。同一周期内的正距离为 $t(b-1)$，其中 $1≤t<q$，它的余数 $b-t$ 合法。跨周期且小于 $L$ 的距离是补弧
$ L-t(b-1)=(m+3-t)b-(q-t+1). $
若 $t=1$，上式为 $P≥H$。若 $2≤t≤q-1$，所减的 $q-t+1$ 介于 $2$ 与 $q-1$，余数仍合法。其余正距离均至少为 $L≥H$。构造因此可行，与前述唯一性一起给出第二个可行周长。

#parahead("两中心边界")
$q=2$ 时，用中心 $0$ 与 $b-1$。在 $L=P$ 时定理 1 适用。在 $L≥P+1$ 时，补弧 $L-(b-1)≥H$，故任意这样的周长均可行。这也解释了排除步骤中 $t≥2$ 对三中心及以上情形的作用。□

#pagebreak()
= 形式化与独立计算

形式化采用 Lean 4.19.0 和标准库。文件 #code("Rigidity.lean") 中，#code("Packing") 要求不同中心的砖块互不相交。#code("Drift x n L") 要求所有非负下标满足 $x_(i+n)=x_i+L$。补充文件 #code("FiniteRing.lean") 直接要求每个“中心、砖内格点”对所占的模 $L$ 位置互异。它证明了两种模型的等价性，并在有限模型上核实了周长定理、第二周长的唯一形状和有根计数。

#set table(stroke: none, inset: (x: 4pt, y: 4pt))
#table(columns: (45%, 55%), align: (left, left),
  table.hline(stroke: 0.7pt + teal),
  [*论文中的命题*], [*Lean 声明（命名空间 Nonmixed）*],
  table.hline(stroke: 0.35pt + slate),
  [砖块与禁距等价，短区间次序], [#code("packing_iff, saturated_arc")],
  [局部跨度与周期偏差界], [#code("window_law, defect_bound")],
  [最优构型的两个方向与构造], [#code("periodic_rigidity, realize_composition")],
  [有根构型与无重复的分拆目录], [#code("rooted_catalogue, rooted_injective")],
  [目录基数与互异性], [#code("Count.catalogue_count, Count.catalogue_nodup")],
  [周长空档，等号形状，两中心边界], [#code("circumference_band, second_shape, two_spectrum")],
  [有限圆环与周期模型逐个构型等价], [#code("FiniteRing.placement_iff")],
  table.hline(stroke: 0.7pt + teal))

两个 Lean 文件都以 #code("--trust=0") 和警告视为错误的选项通过核查。命令见随稿说明。公理清单所列依赖属于 Lean 的标准逻辑基础（#code("propext")、#code("Classical.choice")、#code("Quot.sound")）。程序 #code("check.py") 直接从砖块的有向点差建立冲突表，再穷举包含原点的中心集。#refn(4,leanref)

在 $2≤q≤6$、$q+1≤b≤q+5$、$q-1≤m≤q+2$ 的 100 组参数中，程序找到了 2,255 个最小周长有根装填，在线段上找到同数的等号窗口。对各组的 $P+1,dots,P+b-1$ 共 600 个圆环作了独立枚举，其中 440 个无解，其余圆环共有 520 个有根装填。七点例子在连续六个周长上的有根计数依次为 $6,0,0,0,0,3$。

第二个程序 #code("literal_audit.py") 逐格放置砖块，以格点重合和剩余空间为剪枝条件。它在 210 组参数、16,005 个“参数与周长”组合上核对了周长结论。在另选的一批圆环上，程序遍历了不同中心数下的 30,873 个有根装填，逐一核对等号分类及偏差界。七点例子若把所有平移视为等价，则上述六个计数变为 $2,0,0,0,0,1$。

#parahead("研究范围与工具披露")
定理 2 确定 $q≥3$ 时 $P+b$ 以下的完整周长谱。更大周长的分类以及第一段间距大于 $1$ 时的等号结构，是此方法留下的问题。梁家聪提出研究委托、查重与形式化验证要求，并指定署名。OpenAI Codex 在此委托下进行了具体选题、证明推导、Lean 编码、独立枚举和初稿撰写。本版本供署名作者核阅。

#parahead("参考文献")
#set text(size: 10pt)
#set par(leading: 0.48em, spacing: 0.42em)
［1］J. M. Carraher, D. Galvin, S. G. Hartke, A. J. Radcliffe, D. Stolee. On the independence ratio of distance graphs. _Discrete Mathematics_ *339* (2016), 3058–3072. #link(car)[doi:10.1016/j.disc.2016.05.018].

［2］A. Natalchenko, A. Sagdeev. Packing Density of Sets With Only Two Nonmixed Gaps. _Journal of Graph Theory_ *110* (2025), 263–271. #link(ns)[doi:10.1002/jgt.23269].

［3］C. Davis, with GPT-6.2 Astra. _Packing sets with two nonmixed gap lengths_. Public proof note, November 2026, unrefereed. #link(davis)[作者公开证明及版本记录]（2026-12-02 查阅）.

［4］The Lean Language Reference. _Axioms_. #link(leanref)[Lean 官方文档]（2026-12-02 查阅）.
