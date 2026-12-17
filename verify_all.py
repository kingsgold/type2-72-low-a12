#!/usr/bin/env python3
"""Standalone verification suite for Type II [72, 36, 12] low-A12 codes (v2.0.0)."""
from __future__ import annotations

import json
import random
import subprocess
import sys
import tempfile
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "scripts"))

from invariants72 import automorphisms, check, gleason, hist, invariants, permute, power  # noqa: E402

SEEDS = [
    263105766582384757377388335872531412495,
    93424915493259062636377558750552249488,
    233468749409804601491204275303131334911,
    61394254319453153484051965746902963805,
    205270302325620082225513535061281465684,
]
VISITS = [comb(36, k) for k in range(1, 7)]
DIRECT = sum(comb(36, k) for k in range(1, 9))


def bits(x: int, n: int = 72) -> str:
    return f"{x:0{n}b}"[::-1]


def number(s: str) -> int:
    return int(s[::-1], 2)


def reduce_vector(x: int, basis: dict[int, tuple[int, int]], coeff: int = 0) -> tuple[int, int]:
    while x:
        p = x.bit_length() - 1
        if p not in basis:
            break
        y, label = basis[p]
        x ^= y
        coeff ^= label
    return x, coeff


def triangular(rows: list[int]) -> dict[int, tuple[int, int]]:
    result: dict[int, tuple[int, int]] = {}
    for i, row in enumerate(rows):
        x, label = reduce_vector(row, result, 1 << i)
        if x:
            result[x.bit_length() - 1] = x, label
    return result


def combine(rows: list[int], coeff: int) -> int:
    v = 0
    for i, row in enumerate(rows):
        if (coeff >> i) & 1:
            v ^= row
    return v


def type_ii(rows: list[str]) -> tuple[list[int], dict[int, tuple[int, int]]]:
    check(type(rows) is list and len(rows) == 36, "row count")
    check(
        all(type(s) is str and len(s) == 72 and not set(s) - {"0", "1"} for s in rows),
        "non-binary or wrong width",
    )
    g = list(map(number, rows))
    basis = triangular(g)
    check(len(basis) == 36, "rank")
    check(all(s.count("1") % 4 == 0 for s in rows), "weight mod 4")
    check(not any((r & s).bit_count() % 2 for r in g for s in g), "nonzero Gram")
    return g, basis


def mask(indices) -> int:
    return sum(1 << i for i in indices)


def information_sets(g: list[int], order) -> tuple[list[int], list[int]]:
    order = list(order)
    check(sorted(order) == list(range(72)), "column permutation")
    piv: dict[int, tuple[int, int]] = {}
    left, right = [], []
    for j in order:
        col = sum(((r >> j) & 1) << i for i, r in enumerate(g))
        v, _ = reduce_vector(col, piv)
        if v:
            piv[v.bit_length() - 1] = v, 0
            left.append(j)
        else:
            right.append(j)
    for part in (left, right):
        m = mask(part)
        check(len(part) == len(triangular([r & m for r in g])) == 36, "not an information set")
    check(mask(left) ^ mask(right) == (1 << 72) - 1, "not complementary")
    return left, right


def run_cpp(bin_path: Path, mode: str, lines: list[str]) -> list[str]:
    r = subprocess.run(
        [str(bin_path), mode],
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    check(not r.stderr, f"unexpected C++ diagnostic: {r.stderr}")
    return r.stdout.splitlines()


def enumerate12(bin_path: Path, rows: list[str], parts: tuple[list[int], list[int]]):
    header = [" ".join(map(str, part)) for part in parts]
    hits = [set(), set()]
    visits = [None, None]
    for line in run_cpp(bin_path, "words", header + rows):
        tag, raw_side, data = line.split(" ", 2)
        side = int(raw_side)
        check(side in (0, 1), "invalid side")
        if tag == "V":
            check(visits[side] is None, "duplicate visit counter")
            visits[side] = list(map(int, data.split()))
        else:
            check(tag == "H" and len(data) == 72 and set(data) <= {"0", "1"}, "invalid output")
            x = number(data)
            check(0 < x.bit_count() <= 12 and x not in hits[side], "bad weight or in-side duplicate")
            hits[side].add(x)
    check(visits == [VISITS, VISITS], "incomplete subset traversal")
    words = hits[0] | hits[1]
    for part, got in zip(parts, hits):
        m = mask(part)
        check(got == {x for x in words if 1 <= (x & m).bit_count() <= 6}, "wrong overlap")
    counts = Counter(x.bit_count() for x in words)
    check(set(counts) <= {4, 8, 12}, "not doubly even")
    return words, {
        "counts": [counts[k] for k in (4, 8, 12)],
        "hits": [len(hits[0]), len(hits[1])],
        "overlap": len(hits[0] & hits[1]),
    }


def count16(bin_path: Path, g: list[int]) -> dict:
    left, right = information_sets(g, range(72))
    blocks = []
    for info, other in ((left, right), (right, left)):
        m = mask(info)
        basis = triangular([r & m for r in g])
        for i in info:
            remainder, coeff = reduce_vector(1 << i, basis)
            x = combine(g, coeff)
            check(remainder == 0 and x & m == 1 << i, "projection solve")
            blocks.append("".join(str((x >> j) & 1) for j in other))
    out = [list(map(int, line.split())) for line in run_cpp(bin_path, "count16", blocks)]
    check(len(out) == 2 and all(len(r) == 17 and r[0] == DIRECT for r in out), "direct coverage")
    counts = [out[0][k] + out[1][k] for k in range(1, 17)]
    check(not any(a for k, a in enumerate(counts, 1) if k % 4), "direct non-Type II weight")
    return {"counts": counts[3::4]}


def run_controls(bin_path: Path) -> dict:
    rows = [
        "0" * (8 * i) + s + "0" * (64 - 8 * i)
        for i in range(9)
        for s in ["11111111", "11110000", "11001100", "10101010"]
    ]
    g, _ = type_ii(rows)
    bad = [
        (rows[1:], "row count"),
        ([rows[0][1:]] + rows[1:], "non-binary or wrong width"),
        (["2" + rows[0][1:]] + rows[1:], "non-binary or wrong width"),
        ([rows[1]] + rows[1:], "rank"),
        (["0" + rows[0][1:]] + rows[1:], "weight mod 4"),
        ([rows[0], "111000001" + "0" * 63] + rows[2:], "nonzero Gram"),
    ]
    for malformed, reason in bad:
        try:
            type_ii(malformed)
        except ValueError as exc:
            check(str(exc) == reason, f"wrong rejection: {exc}")
        else:
            raise ValueError(f"missed rejection {reason}")
    target = power([1, 14, 1], 9)[1:5]
    words, trial = enumerate12(bin_path, rows, information_sets(g, range(71, -1, -1)))
    check(trial["counts"] == target[:3] and trial["overlap"] > 0 and len(words) == sum(target[:3]), "E8^9 mismatch")
    check(count16(bin_path, g)["counts"] == target, "E8^9 direct mismatch")
    cycle = automorphisms([3, 6, 12, 9], 4, lambda p: p[0] == 0)
    check(cycle["block_aut"] == 8 and cycle["code_aut"] == 2 and cycle["branches"] > 0, "C4 aut mismatch")
    return {"invalid_rejected": len(bad), "e8_9_counts": target, "c4_aut": 8}


def certify_witnesses(words: set[int], g: list[int], basis: dict[int, tuple[int, int]]) -> dict[str, str]:
    cert: dict[str, str] = {}
    for x in words:
        rem, coeff = reduce_vector(x, basis)
        check(x.bit_count() == 12 and rem == 0 and combine(g, coeff) == x, "not a weight-12 member")
        check(all((x & r).bit_count() % 2 == 0 for r in g), "nonzero syndrome")
        cert[bits(x)] = bits(coeff, 36)
    return dict(sorted(cert.items()))


def verify_record66_file(cert: dict[str, str], rows: list[str]) -> None:
    path = ROOT / "certificates" / "record66_witnesses.txt"
    pairs = [line.split() for line in path.read_text(encoding="ascii").splitlines()]
    check(len(pairs) == 66 and dict(pairs) == cert, "record66_witnesses.txt mismatch")
    for x, c in pairs:
        check(len(x) == 72 and len(c) == 36 and x.count("1") == 12 and set(x + c) <= {"0", "1"}, "record width/wt")
        regenerated = "".join(
            str(sum(int(row[j]) for row, bit in zip(rows, c) if bit == "1") % 2) for j in range(72)
        )
        check(regenerated == x, "literal row combination differs")


def verify_code(
    bin_path: Path, entry: dict, streams: list[random.Random], partitions: set
) -> tuple[dict, dict]:
    cert_path = ROOT / "certificates" / entry["file"]
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    rows = data["rows"]
    g, basis = type_ii(rows)
    trials = []
    reference = None
    for stream in streams:
        order = list(range(72))
        stream.shuffle(order)
        parts = information_sets(g, order)
        key = tuple(sorted(map(mask, parts)))
        check(key not in partitions, "unordered pair repeated")
        partitions.add(key)
        words, t = enumerate12(bin_path, rows, parts)
        if reference is None:
            reference = words
        check(words == reference, "word set mismatch across information sets")
        trials.append(t)
    claim = int(entry["A12"])
    check(len(trials) == 5 and all(t["counts"] == [0, 0, claim] for t in trials), f"A12 mismatch on {entry['id']}")
    cert = certify_witnesses(reference, g, basis)
    if entry["id"] == "C001":
        verify_record66_file(cert, rows)
    inv = invariants(reference)
    direct = count16(bin_path, g)
    coeffs, enum = gleason(len(reference))
    check(direct["counts"] == enum[1:5], "direct count16 differs from Gleason")
    check(coeffs[3] == entry["alpha"], "alpha mismatch")

    summary = {
        "id": entry["id"],
        "file": entry["file"],
        "tier": entry["tier"],
        "A12": claim,
        "alpha": coeffs[3],
        "A16": direct["counts"][3],
        "A20": enum[5],
        "intersections": inv["intersections"],
        "degrees": inv["degrees"],
        "weight12_span_rank": len(triangular(list(reference))),
    }
    if entry["id"] == "AS330":
        def preserves(p):
            return all(reduce_vector(permute(r, p), basis)[0] == 0 for r in g)
        group = automorphisms(list(reference), 72, preserves)
        check(group["code_aut"] == 1, "AS330 automorphism order is not 1")
        columns = [{s for s in cert if s[i] == "1"} for i in range(72)]
        profiles = [hist(len(c & d) for j, d in enumerate(columns) if i != j) for i, c in enumerate(columns)]
        ntypes = len({tuple(p.items()) for p in profiles})
        check(ntypes == 72, "AS330 singleton partition refinement failed")
        summary["aut_order"] = 1
        summary["unique_link_histograms"] = ntypes
    return summary, inv


def main() -> int:
    catalog = json.loads((ROOT / "certificates" / "catalog.json").read_text(encoding="utf-8"))["codes"]
    with tempfile.TemporaryDirectory(prefix="code72_verify_") as tmpdir:
        bin_path = Path(tmpdir) / "enumerate72"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(ROOT / "scripts" / "enumerate72.cpp"),
                "-o",
                str(bin_path),
            ],
            check=True,
        )
        ctrl = run_controls(bin_path)
        streams = [random.Random(seed) for seed in SEEDS]
        partitions = set()
        results = []
        invs = {}
        for entry in catalog:
            summary, inv = verify_code(bin_path, entry, streams, partitions)
            results.append(summary)
            invs[entry["id"]] = inv
        check(len(partitions) == 5 * len(catalog), "partition count mismatch")

        sub264_ids = [e["id"] for e in catalog if e["tier"] == "sub_264"]
        sep_counts: Counter[str] = Counter()
        for a, b in combinations(sub264_ids, 2):
            why = next((k for k in invs[a] if invs[a][k] != invs[b][k]), "unresolved")
            check(why != "unresolved", f"unresolved equivalence between {a} and {b}")
            sep_counts[why] += 1

    report = {
        "version": "2.0.0",
        "all_passed": True,
        "controls": ctrl,
        "total_codes_verified": len(results),
        "sub_264_count": len(sub264_ids),
        "random_is_trials_per_code": 5,
        "sub264_pairs_separated": dict(sep_counts),
        "total_sub264_pairs": sum(sep_counts.values()),
        "codes": results,
    }
    (ROOT / "verification_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        f"VERIFIED_ALL_PASS codes={len(results)} sub264={len(sub264_ids)} "
        f"pairs_separated={sum(sep_counts.values())} min_A12={results[0]['A12']} "
        f"asym_A12={results[-1]['A12']} asym_aut={results[-1]['aut_order']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
