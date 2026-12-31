# 复验指引

在 `r11_pi/` 运行；不需要也不允许写旧轮次。只读复验已有回传无需联网或申请算力。先定义下方的 `light`，然后执行：

```sh
light python3 -B lead_audit/finish.py c5o c5x c5y --cover kg06 --motion kg06 --upper kg07 --flags kg08
```

`runs/` 下每次尝试各有独立目录，成功运行的 `input.py` 是当次打包快照。重新运行选**未占用**的新标签，不回收别人的会话。

```sh
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.local/bin:$PATH"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
light() {
  env OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 nice -n 10 prlimit --as=3221225472 -- timeout 90 "$@"
}
light python3 -B guard.py
light python3 -B test_rate_gate.py
light python3 -B ../verify.py --self-test
light python3 -B ../verify.py --score ../best_world_record_code72.json
bash lean_check.sh
bash lean_check.sh FrameBound
bash lean_check.sh Moment
bash lean_check.sh FullRank
bash lean_check.sh ZeroCover
bash lean_check.sh Uniform
bash lean_check.sh Labels16
bash lean_check.sh FrameCount
```

仅打包、核对回传、轻量验收在本机。搜索、代数枚举、DRAT 证明生成、C++ 冷审只在已授权的 Colab 或私有 Kaggle 作业中执行。`launch.sh` 会做全账号和目标账号预检，使用带超时的临时 `run`，结束后查会话和用量。不要直接在本机执行 `job*.py`、`remote.py`、`cold.py` 或 `seeds.py`。

合并版：`light python3 -B bundle.py` 打包后，只选一种云。Kaggle 走 `bash kaggle.sh t4 <本地新标签> kg_combined.py 4190`，固定远端 slug `code72-r11pi`，私有且禁联网；`rate_gate.py` 自动随机错峰、处理 SaveKernel 429、保存跨次退避状态。Colab 走 `bash launch.sh auto T4ram <本地新标签> combined.py`。合并版在空目录重新编译并在另一子进程冷审，`lead_audit/check.py` 的两个标签用同一个值。

分步版（不与合并版并发）：

```sh
light python3 -B package.py
bash launch.sh auto T4 replay1 job.py
light python3 -B collect.py replay1
light python3 -B build_cold.py replay1
bash launch.sh auto cpu replay2 job_cold.py
light python3 -B collect.py replay2
```

如 GPU 分配连续失败，Colab 高内存 CPU 备选为 `light python3 -B package.py --high-mem` 与 `bash launch.sh auto cpu replaycpu job_cpu.py`。它保留 c=14、A12 ≤ 198 或奇阶群的分解，和完整 GPU 批量的范围不同。仅在高内存也无配额时可用 `light python3 -B package.py --standard` 与 `bash launch.sh auto standard replaystd job_standard.py`，只取 A12=66 和 A12 ≤ 282 的奇阶父码。按实际成功批次的标签收集并冷审。

`c5o` 回传完整但本地收尾失败，不能单独结案。`light python3 -B compare.py c5n c5o` 验证交集。用 `light python3 -B build_cold.py c5o --gpu` 重建冷审素材。以下命令从 `c5q` 的输入快照取出这些素材（该次未分配到卡，不用其计算结果），剔除全量预期表，再加上点对矩松弛的检查。二选一：

```sh
# 纯 CPU 冷审和下界；若主机池分配失败，V5E1、V6E1 提供另一主机池。
light python3 -B pack_confirm.py c5o c5q --cpu
bash launch.sh 20108 V5E1 confirmcpu confirm_cpu.py 3360
# 或用 GPU 额外盲重算完整表
light python3 -B pack_confirm.py c5o c5q
bash launch.sh auto T4 confirmgpu confirm.py 3550
```

两种都要求新任务退出码 0、冷审块和原始回传逐字段相等，并校验返回的整数证书。只有后者要求新 GPU 表的回收项、分桶和留样全部相同。具体结果以 `lead_audit/audit_r11_pi.json` 为准。

若需要独立 CUDA 全表回放（输入带预期表），改用 `light python3 -B build_cold.py replay1 --gpu` 及 `bash launch.sh auto T4ram replaygpu job_cold_gpu.py`。这一路在新的 VM 比较所有分桶、正例与留样，再启动双 C++ 核验；如未拿到卡，则普通 CPU 冷审不包含这项。

`light python3 -B build_census.py c5o` 打包低分全表不变量核对，GPU 入口为 `bash launch.sh auto T4ram <新标签> job_census.py 3800`。运行后先 `light python3 -B collect.py <新标签>`。主审计通过后用 `light python3 -B lead_audit/census_check.py <新标签> --publish` 写独立报告，再省略 `--publish` 只读复验。该表按精确整数元组分区，同元组不据此判等价。

另一区间 264 ≤ A12 ≤ 336：`light python3 -B build_upper.py c5o c5y` 从相同源码生成只改分数边界与时限的云端包，`bash kaggle.sh t4 <新标签> kg_upper.py 8400`。成功后先 `collect.py`，再给合并审计附 `--upper <新标签>`，同时检查两个区间之和等于主表扣掉全部 337 哨兵后的计数。重新运行只能用原来的固定远端 slug；若本轮已成功，不要为了本地验证再次推送。

移动部分另用 `light python3 -B build_mobile.py c5o --census c5y --cover-from c5x --seconds 11700 --limit 4500000`。先验证图着色分支证书，再做移动搜索。生成的是两种入口的同一个任务，只能选一个：Colab `bash launch.sh auto T4ram <新标签> job_motion.py 14000`，或 Kaggle `bash kaggle.sh t4 <新标签> kg_motion.py 14000`。`FRAME_RECOVERY` 要求所有已选父码的秩 11 最小值、A12(E) 同时正确；`FULL_CONTROL_OK` 要求首个父码的秩 12 全分桶一致。若先用 `light python3 -B build_cover.py c5o c5x` 和 `bash launch.sh auto V5E1 <新标签> job_cover.py 370` 单独生成了图证书，就省略 `--cover-from c5x`，避免重复工作。`--include-lp` 仅供没有独立矩松弛任务时合并使用，需相应增加外层时限。成功后按标签运行 `collect.py`、`lead_audit/motion_check.py <新标签> --publish` 和不带 `--publish` 的复核。这一波的结构检查和新类列表单独保存，不与原始 149 份分解的计数相加。

GPU 分配失败时，云端主机备选为 `light python3 -B build_mobile.py c5o --census c5y --cover-from c5x --host --seconds 2400 --limit 16000`，再运行 `bash launch.sh auto cpu <新标签> job_host.py 4450`；`cpu` 也可换成有配额的 `standard`、`V5E1` 或 `V6E1`。主机版复用 `c5n` 的独立直方图，最多取 8 个过筛约化基做满秩延拓，随机序列与 CUDA 版不同。两者不同时启动。

主表用 `light python3 -B lead_audit/check.py <搜索标签> <冷审标签> --publish` 生成 `lead_audit/primary.json`。首次合并先用 `light python3 -B lead_audit/finish.py c5o c5x c5y --cover kg06 --motion kg06 --upper kg07 --publish` 生成初始 `verified.json`。独立群阶上界包由 `light python3 -B build_flags.py` 生成，只需私有离线 CPU。`kg08` 已有完整回传，复验不要重推。最终合并采用本文开头的命令，只有确需重建 `verified.json` 和 `lead_audit/audit_r11_pi.json` 时才追加 `--publish`。`kg06` 是图证书与移动搜索的同一批输入。`--publish` 只写本目录内的 JSON，不联网。已交付的结果省略 `--publish` 只读复验。`lead_audit/partial_evidence.json` 是 `c5o` 本地收尾失败时的历史快照，保留作诊断；以合并审计为准。`collect.py` 按块偏移、长度和压缩流完整性校验输出。`table.json` 中 `bins` 为 `[分解编号,库编号,构造条数,最小值或337,分桶]`；`hits` 为 `[分解编号,库编号,行号,A12,投影基的各行]`。`split.json` 的 `source` 从 0 开始索引 r10 `all_unique_codes`，`order` 将坐标重排为五循环在前、固定点在后。位 0 对应矩阵串最左字符。`parity.json` 包含原始证明和 CNF 两个字符串。
