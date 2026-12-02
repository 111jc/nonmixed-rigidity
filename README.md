# 两段间距整数装填的最优周期构型与周长空档

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741914`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741914) · [GitHub Release](https://github.com/111jc/nonmixed-rigidity/releases/tag/v1.0.0)

[中文阅读稿](paper/zh.pdf) · [本次运行日志](review/run.log)

在 2 ≤ q < b、m ≥ q−1 的模型下刻画周期取等构型。当 q ≥ 3 时，恰放 q 块的前两个可行周长为 P 和 P+b−1，其中 P=(m+2)b−q。

## 复核结果与发表范围

主证明与有限环模型合计 25 项公理报告通过。逐格检查了 210 组参数的 16,005 个参数与周长组合。

q=2 时从 P 起每个整数周长均可行。既有密度和构造须按前作归属，稿件的重点是取等分类、空档与唯一性。 [既有装填界与构造](https://arxiv.org/html/2407.01101v2)

仓库引用条目沿用稿内姓名梁家聪（Jiacong Liang），版本状态为作者审阅稿。[引用条目](CITATION.cff)

## 代码、原稿与证据

[有限环证明](source/FiniteRing.lean) · [逐格枚举](source/literal_audit.py) · [版本区别与文献](source/research-notes.txt)

`source/` 保存核验时所用的原版工程和原稿相对路径。`paper/` 给出本次整理的阅读稿，原稿版本或本地校订号为 1.1。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Python 3.10+。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py nonmixed-rigidity
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
