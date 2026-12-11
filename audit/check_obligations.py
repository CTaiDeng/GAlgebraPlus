from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

parser = ArgumentParser(description="Check the fourteen original results, the 44 source subjects and the separate P=NP obligation against the manuscript and build evidence.")
parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
parser.add_argument("--receipt", type=Path)
parser.add_argument("--evidence", type=Path, help="Evidence file for this work tree; defaults to the archived LEAN_BUILD_EVIDENCE.txt")
parser.add_argument("--pdf", type=Path, help="Rebuilt PDF entity for this work tree; defaults to the archived root PDF")
args = parser.parse_args()
if not __debug__:
    parser.error("Run without -O so all verification checks are active.")
root = args.root.resolve()
project = root / "GAlgebraPlus"
import check_mapping as checker

eq, impl, exact = "双向等价", "充分回读", "精确读数"
endpoint = "有限端点的条件延拓回读"
prime = "prop:prime-additive-readback"
grh = "thm:grh-localized-moments"
flux = "prop:kinetic-contact-flux"
joint = "thm:kinetic-joint-budget"
rows = [
    ("经典黎曼猜想", eq, ["thm:grh-family-readback", "thm:xi-moment-readback"],
     r"\mathsf E_\zeta", "实际秩一完备函数的负对数导数与全部 Taylor 系数给出每个实多项式上的矩倍数关系。给定全秩见证，限制到平凡分量、约去 2，再施用经典回读。"),
    ("带光滑紧支外力", impl, ["lem:flow-period-controlled-inverse", "thm:flow-period-pulse-readback"],
     r"\mathsf E_{\rm per}", "单位黏性下合法完整周期有非零解时，回读覆盖全部正黏性。"),
    ("二元哥德巴赫", eq, [prime], "G_2(N)>0", "逐偶数 N≥4 的加权和频正性与存在素数分拆等价。"),
    ("孪生素数", eq, [prime], "T_{(0,2)}", "Abel 迹在 t↓0 发散与孪生素数对首项无界等价。"),
    ("Hardy–Littlewood", eq, [prime], r"\mathfrak S", "对每组固定互异可容许偏移，加权与普通素数组计数的渐近式等价。"),
    ("勒让德", eq, [prime], "I(m)>0", "逐整数 m≥1 的开平方区间内素数对数权重之和为正与存在素数等价。"),
    ("原始 Dirichlet", eq, ["thm:dirichlet-analytic-input", grh], r"\mathsf E_\pi", "每个原始特征的实际解析输入、逐纤维局部化矩判据及正反回读。"),
    ("有理数域上的全秩", eq, [grh, "thm:grh-family-readback"], r"\mathsf E_\pi", "在已核验的解析输入下，覆盖有理数域所有秩与标准尖点自守纤维的矩条件与全族零点命题等价。全秩结论蕴含经典特例。"),
    ("硬球多体相流", exact, [flux], "可积入射", "固定合法参数、同一制备中的可交换标签和可积入射接触迹下的两种归一化通量。"),
    ("BBGKY →", impl, [flux, joint], "同地乘积", "固定 δ、共同粒子时间窗；初值、输运及入射接触配对收敛到所列读数。"),
    ("玻尔兹曼 →", impl, ["prop:kinetic-nsf-moment-closure", joint], "逆证书", "近 Maxwell 共同光滑窗内的二阶展开、碰撞逆与矩测试。"),
    ("幂律联合极限", impl, [joint, "prop:kinetic-equilibrium-joint", "thm:research-kinetic-entropy"], "o(", "共同窗两层误差之和为 o(δ) 足够。对 Maxwell 平衡及宏观零场、相对扰动一致为 o(δ) 的合法制备，任意固定 T,κ>0 时，原幂律域内恰在 0<β<1/2 已实际回读。"),
    ("环面硬球玻尔兹曼", impl, [endpoint], "重启", "给定局部唯一解、合法重启和有限端点延拓控制；同类全局非负经典解存在且唯一。"),
    ("周期无外力 Navier", impl, [endpoint], "重启", "对每个正黏性和所列无散初值，在共同的重启及端点控制下延拓，压力取空间均值零。"),
]
need = {
    "thm:research-kinetic-entropy": [r"\epsilon_\delta=o(\delta)", r"\beta<1/2", "零场", "质量亏损"],
    "thm:xi-moment-readback": [r"\forall p\in\RR[t]", r"\Longleftrightarrow", r"\mathsf B_{\mathbf 1}"],
    "lem:flow-period-controlled-inverse": [r"0<\beta<1/2", "有界线性右逆"],
    "thm:flow-period-pulse-readback": ["非零", "零初值", "有界总动能", "全部正黏性", r"\nu^{5/2}"],
    prime: [r"G_2(N)", r"T_{(0,2)}", r"R_{\mathbf h}(X)", "I(m)>0", r"(\log X)^k", r"(m+1)^2"],
    "thm:dirichlet-analytic-input": ["原始 Dirichlet", "导子", "整延拓"],
    grh: [r"\forall\rho", r"\forall p\in\RR[t]", "中心重数"],
    "thm:grh-family-readback": [r"\forall n\ge r", r"\forall\pi", "已核验解析输入",
        r"L(s,\pi_0)=\zeta(s)", r"B_{\pi_0}=\xi^2", r"R_{\pi_0}=2R", r"\mathcal L_{\pi_0}=2\mathcal L",
        r"\Pi(1,\pi_0)", r"p\in\RR[t]", r"D_\zeta(\pi_\zeta)", r"\mathsf P_{\rm GRH}^{\ge1}(\QQ)\Rightarrow\mathsf B_{\mathbf1}",
        r"A_{\pi_0}(z)=D(z)^2", r"\mathcal L_{\pi_0}(q)=2\mathcal L(q)", r"\lean{grh_trivial_xi_readback}"],
    flux: [r"P_{k,j}P_{N,k}=P_{N,j}", "(N-k)a^2", r"\lambda a^2", "收敛到同地乘积", r"Q(f,f)"],
    "prop:kinetic-nsf-moment-closure": [r"o(\delta^2)", "两个输运源", r"L^{-1}", "两个系数"],
    joint: [r"D_{\rm BG}+D_{\rm kin}=o(\delta)", r"s\le T/\delta", r"\kappa>0"],
    "prop:kinetic-equilibrium-joint": [r"0<\beta<1/2", r"\mathbb E[N]a^2", "截断动量恒为零"],
    endpoint: ["局部唯一性", "统一正下界", "延伸越过端点", "非负性", "压力取空间均值零"],
}
def read(path):
    return path.read_text(encoding="utf-8")


def status_text(cell):
    return cell.strip().replace("**", "").rstrip("。")


maps = {r["label"]: r for r in json.loads(read(project / "proof-map.json"))}
blocks = {}
for path in sorted((project / "parts").glob("*.texinc")):
    if path.name == "mapping.texinc":
        continue
    body = read(path)
    for block in checker.PROOF_BLOCK.finditer(body):
        labels = checker.TEX_LABEL.findall(block[0])
        if len(labels) == 1 and labels[0] in need:
            blocks[labels[0]] = path, body.count("\n", 0, block.start()) + 1, block[0]
    marker = r"\begin{remark}[" + endpoint + "]"
    if marker in body:
        start = body.index(marker)
        end = body.index(r"\end{remark}", start) + len(r"\end{remark}")
        blocks[endpoint] = path, body.count("\n", 0, start) + 1, body[start:end]
assert set(blocks) == set(need)
archive_path = (root / "LEAN_BUILD_EVIDENCE.txt").resolve()
evidence_path = (args.evidence or archive_path).resolve()
evidence = read(evidence_path)
# Explicitly passing the standard transcript uses the same edition manifest as the default.
if evidence_path == archive_path:
    manifest = read(root / "audit/evidence-index.sha256")
    digest = sha256(archive_path.read_bytes()).hexdigest()
    assert f"TRANSCRIPT {digest}  LEAN_BUILD_EVIDENCE.txt" in manifest
else:
    manifest = evidence
checksums = re.findall(r"^([a-f0-9]{64})  ([^\r\n]+)$", manifest, re.M)
lean = project / "lean"
expected = [*lean.rglob("*.lean"),
            *(project / name for name in (".gitignore", "lean-toolchain", "lakefile.toml", "lake-manifest.json")),
            *(project / name for name in ("proof-map.json", "proof-index.md", "sources.json")),
            *(project / "parts").glob("*.texinc"), root / "GAlgebraPlus_lawspace_proofs.tex",
            root / "audit/check_obligations.py", root / "audit/check_mapping.py", root / "audit/check_physics.py",
            root / "audit/check_remaining.py",
            root / "scripts/pnp_median_frame.py", root / "scripts/pnp_nae_energy.py",
            root / "scripts/pnp_nae_ports.py", root / "scripts/pnp_pair_moments.py",
            root / "scripts/pnp_affine_ports.py",
            root / "scripts/pnp_separator_blocks.py",
            root / "scripts/pnp_recompute_blocks.py",
            root / "scripts/pnp_balanced_cuts.py",
            root / "scripts/pnp_spin_folds.py",
            root / "scripts/pnp_majority_cells.py",
            root / "scripts/pnp_exterior_fields.py",
            root / "scripts/pnp_one_violation.py",
            root / "scripts/pnp_cubic_phase.py",
            root / "scripts/pnp_quadratic_fibres.py",
            root / "scripts/pnp_field_pencil.py",
            root / "scripts/pnp_polar_algebra.py",
            root / "scripts/pnp_ring_fibres.py",
            root / "scripts/pnp_dual_numbers.py",
            root / "scripts/pnp_residue_observations.py",
            root / "scripts/pnp_observation_matching.py",
            root / "scripts/pnp_box_lp.py",
            root / "scripts/pnp_box_lattice.py",
            root / "scripts/pnp_box_guard.py",
            root / "scripts/pnp_lattice_fibres.py",
            root / "scripts/pnp_box_receipt.py",
            root / "scripts/pnp_choice_projection.py",
            root / "scripts/pnp_choice_proof.py",
            root / "scripts/pnp_syndrome_quotient.py",
            root / "scripts/pnp_syndrome_collision.py",
            root / "scripts/pnp_cut_energy.py",
            root / "scripts/pnp_roof_cuts.py",
            root / "scripts/pnp_voronoi_frame.py",
            root / "scripts/pnp_phase_system.py",
            root / "scripts/pnp_palette_fibres.py",
            root / "scripts/pnp_spin_projection.py",
            root / "scripts/pnp_matching_boundary.py",
            root / "scripts/pnp_spin_gram.py",
            root / "scripts/pnp_balanced_quartets.py",
            root / "scripts/pnp_spin_minimum.py",
            root / "scripts/pnp_interval_field.py",
            root / "scripts/pnp_metric_field.py",
            root / "scripts/pnp_hypermetric_field.py",
            root / "scripts/gpde_transport.py",
            root / "scripts/gpde_observation_radius.py",
            root / "scripts/gpde_joint_radius.py",
            root / "scripts/pnp_joint_poisson.py",
            root / "scripts/gpde_energy_radius.py",
            root / "scripts/gpde_energy_graph.py",
            root / "scripts/gpde_mode_order.py",
            root / "scripts/gpde_twin_probes.py",
            *(project / "examples").glob("*.json"), *(project / "examples").glob("*.lean")]
names = {p.relative_to(root).as_posix() for p in expected}
assert len(checksums) == len(names) and {p for _, p in checksums} == names, "Audit input manifest differs from the project"
for h, relative in checksums:
    assert sha256((root / relative).read_bytes()).hexdigest() == h, relative
inputs = "".join(f"{h}  {name}\n" for h, name in sorted(checksums, key=lambda row: row[1]))
assert "输入集合 SHA-256 " + sha256(inputs.encode()).hexdigest() in manifest
decls = {n for r in maps.values() for n in r["lean"]}
audit_names = re.findall(
    r"^'(GAlgebra\.[^'\r\n]+)' (?:does not depend on any axioms|depends on axioms:\s*"
    r"\[[\w.]+(?:,\s*[\w.]+)*\])$", evidence, re.M)
assert len(decls) == len(audit_names) and set(audit_names) == decls
rank_one = {"GAlgebra." + name for name in (
    "XiArithmetic.completionApprox", "grh_trivial_xi_arithmetic", "grh_trivial_xi_limit",
    "XiTaylorGerm", "grh_trivial_xi_factors", "grh_trivial_moment_scale",
    "grh_trivial_moment_readback", "grh_trivial_xi_square", "grh_xi_regular", "grh_trivial_xi_resolvent",
    "TaylorSeries.deriv_product", "TaylorSeries.resolvent_square", "grh_trivial_xi_coeff", "grh_trivial_xi_moment",
    "grh_trivial_xi_readback")}
assert rank_one <= set(maps["thm:grh-family-readback"]["lean"])
assert "GAlgebra.grand_riemann_rank_one_readback" in maps["lem:grh-rank-one-base"]["lean"]
audit_doc = next((root / "src/markdown").glob("1795704572379_*.md"))
article = read(audit_doc)
sections = re.findall(r"^### 2\.(\d+) (.+)$", article, re.M)
table = [(n, line.split("|")[1:-1]) for n, line in enumerate(read(project / "README.md").splitlines(), 1)
         if line.startswith(("| 最初 |", "| 追加 |", "| 全秩子义务 |", "| 联合极限子义务 |"))]
summary_doc = next((root / "src/markdown").glob("1795691852770_*.md"))
summary_rows = [line.split("|")[1:-1] for line in read(summary_doc).splitlines()
                if line.startswith(("| 最初 |", "| 追加 |", "| 全秩子义务 |", "| 联合极限 |"))]
assert len(table) == len(rows) == len(sections) == len(summary_rows) == 14
out_rows = []
for idx, ((key, kind, refs, symbol, scope), (line, cols), (sn, heading)) in enumerate(zip(rows, table, sections), 1):
    assert len(cols) == 6 and key in cols[1] and int(sn) == idx, key
    expected_links = [
        "parts/kinetic_limit.texinc#L" + str(blocks[ref][1]) if ref == endpoint
        else "proof-index.md#proof-" + ref.replace(":", "-") for ref in refs
    ]
    assert re.findall(r"\]\(([^)]+)\)", cols[-1]) == expected_links, f"{key}: evidence links differ"
    summary = summary_rows[idx - 1]
    status = "原域内精确读数已证" if kind == exact else kind + "已证"
    if "prop:kinetic-equilibrium-joint" in refs:
        status += "。平衡及所列零场扰动子域的原命题已证"
    assert len(summary) == 5 and key in summary[1] and status_text(summary[3]) == status, key
    assert symbol in "".join(cols) and re.search(r"\[.+?\]\(.+?\)", cols[4]), key
    section = article.split(f"### 2.{idx} {heading}\n", 1)[1].split("\n### ", 1)[0].split("\n## ", 1)[0]
    assert all(need[ref] and all(test in blocks[ref][2] for test in need[ref]) for ref in refs), key
    locations = []
    for ref in refs:
        p, line_no, text = blocks[ref]
        anchor = (p.relative_to(project).as_posix() + "#L" + str(line_no))
        # A textual proof may link to a line inside a proposition.
        nums = [int(n) for n in re.findall(re.escape(p.name) + r"#L(\d+)", section)]
        within = any(line_no <= n < line_no + len(text.splitlines()) for n in nums)
        assert ref in section or within or anchor in "".join(cols), (key, ref)
        if ref != endpoint:
            assert ref in maps and r"\begin{proof}" in text and r"\end{proof}" in text
        locations.append({"statement": ref, "source": p.relative_to(root).as_posix() + "#L" + str(line_no),
                          "lean": maps[ref]["lean"] if ref != endpoint else [],
                          "argument": "正文延拓论证" if ref == endpoint else "正文论证及索引列明的 Lean 范围"})
    out_rows.append({"id": idx, "entry": heading, "kind": kind, "status": status, "scope": scope, "register_line": line, "evidence": locations})
counts = Counter(r["kind"] for r in out_rows)
assert counts == {eq: 7, impl: 6, exact: 1}
pdf = (args.pdf or root / "GAlgebraPlus_lawspace_proofs.pdf").resolve()
digest = sha256(pdf.read_bytes()).hexdigest()
assert re.search(r"^配套正式稿 PDF [1-9]\d* 页，SHA-256 " + digest, manifest, re.M)
baseline = re.search(r"^Git 基线 [^\n]*，提交 ([a-f0-9]{40})$", evidence, re.M)
assert baseline, "Missing Git baseline in the archived evidence"
families = checker.research_families(list(maps.values()), project)
subjects = {r["mother"]: r for r in maps.values() if "mother" in r}
research = []
for family, indices in families:
    if family not in checker.RESEARCH_PARTS:
        continue
    for n in indices:
        main = subjects[n]
        supporting = [main, *(r for r in maps.values() if r.get("supplements") == n)]
        research.append({"family": family, "id": n, "subject": main["subject"],
                         "acceptance": main["acceptance"], "scope": main["scope"],
                         "boundary": main["boundary"], "labels": [r["label"] for r in supporting],
                         "lean": sorted({decl for r in supporting for decl in r["lean"]})})
        if "intrinsic_readback" in main:
            research[-1]["intrinsic_readback"] = main["intrinsic_readback"]
native = [r["intrinsic_readback"] for r in research if "intrinsic_readback" in r]
native_types = Counter(e["type"] for r in native for e in r.get("events", [{"type": r["type"]}]))
native_kinds = Counter(r["kind"] for r in native)
models = checker.finite_event_models(checker.read_lean_declarations(project), subjects, project)
model_count = sum(count for count, _ in models.values())
conditional_ids = sorted(n for n, row in subjects.items() if "intrinsic_readback" in row and n not in models)
catalog_text = read(project / "parts/research_families.texinc")
printed_ids = re.search(r"其余 \\\((\d+)\\\) 条登记位于编号 \\\(([\d,]+)\\\)", catalog_text)
assert printed_ids and int(printed_ids[1]) == len(conditional_ids)
assert list(map(int, printed_ids[2].split(","))) == conditional_ids
assert native_types.total() == model_count + len(conditional_ids)
assert f"={model_count}\\) 份完整有符号回执，覆盖 \\({len(models)}\\) 个母题" in catalog_text
assert len(research) == 44 and len(native) == 33
assert native_types == {"A": 18, "B": 5, "AB": 8, "C": 4}
assert native_kinds == {"双向等价": 22, "精确读数": 3, "沿用既有回读": 1, "相对独立性": 1,
                        "相容性界限": 1, "不可判定性": 2, "不可证性": 1, "描述长度界": 1, "不可能性": 1}
event = maps["prop:research-event-readback"]
assert {"GAlgebra.Research." + n for n in
        ("missing_event_atom", "event_replay_exact", "certified_event_iff", "event_profiles",
         "finite_drift_certificates")} <= set(event["lean"])
physics_checks = {
    6: ("A", eq, ["sector_gluing", "sector_dynamics_iff"]),
    25: ("AB", eq, ["spectral_cut_iff", "vacuum_energy_bound", "plaquette_gauge",
                    "plaquette_transfer", "no_uniform_plaquette_gap", "transfer_semigroup_descends",
                    "diagonal_transfer_bound"]),
    30: ("C", exact, ["luders_readback", "geometry_pointer", "phase_pair"]),
    31: ("AB", eq, ["exterior_gram", "exterior_recovery_iff", "phase_corrected_recovery_iff", "radiation_examples"]),
    39: ("A", eq, ["common_prediction_iff", "recurrence_exact", "two_samples_iff"]),
}
physics_rows = [r for r in research if r["family"] == "物理基础与量子理论族"]
assert [r["id"] for r in physics_rows] == list(physics_checks)
assert "物理族五项的独立正负对照" in evidence
for r in physics_rows:
    typ, kind, required = physics_checks[r["id"]]
    result = r["intrinsic_readback"]
    assert (result["type"], result["kind"], r["acceptance"]) == (typ, kind, kind)
    assert {"GAlgebra.Research.Physics." + name for name in required} <= set(r["lean"])
    assert f"FOS-{r['id']:02} negative rejected" in evidence
physics_event = maps["prop:research-physics-events"]
assert {"GAlgebra.Research.Physics." + name for name in
        ("carrier_replay_all", "physics_event_certificates", "physics_event_replay", "physics_profiles")} <= set(physics_event["lean"])
additional = {
    1: ("Logic.independent_of_models", ["continuum"]),
    2: ("Logic.arithmetic_consistent Logic.consistency_boundary Logic.loeb", ["arithmetic"]),
    10: ("Logic.diophantine_reduction", ["polynomial"]),
    28: ("Logic.diagonal_truth Logic.rosser_exclusion", ["proofCode"]),
    29: ("Logic.diagonal_undecidable Logic.nonhalting_iff_invariant", ["machine"]),
    37: ("Logic.incompressible_word Logic.proof_search_ceiling", ["description"]),
    33: ("Life.landscape_duality Life.hitting_time_bound", ["landscape"]),
    40: ("Life.lumping_iff Life.two_bit_transition", ["emergence"]),
    32: ("Information.grounding_iff", ["grounding"]),
    34: ("Information.semantic_collision_iff", ["entropy"]),
    44: ("Information.adaptive_iff Information.hidden_report", ["report"]),
    41: ("Governance.field_expansion Governance.arrow_dictator", ["election"]),
    43: ("Governance.viability_fixed Governance.safe_selector Governance.stable_horizon_iff Governance.capacity_example",
         ["supplied", "inferred", "revision"]),
}
for n, (names, trials) in additional.items():
    row = subjects[n]
    assert {"GAlgebra.Research." + name for name in names.split()} <= set(row["lean"]), n
    assert row["acceptance"] == row["intrinsic_readback"]["kind"], n
    for trial in trials:
        assert f"FOS-{n:02}/{trial}: replay verified, opposite rejected" in evidence, (n, trial)
remaining_event = maps["prop:research-remaining-events"]
assert {"GAlgebra.Research.Remaining." + name for name in
        ("remaining_event_certificates", "remaining_event_replay", "repair_control", "feedback_recovery",
         "governance_routes")} <= set(remaining_event["lean"])
assert "Missing gate, missing atom and losing state verified" in evidence
kinetic = maps["thm:research-kinetic-entropy"]
assert {"GAlgebra.Research.entropy_first_moment", "GAlgebra.Research.optional_edge_cancellation"} <= set(kinetic["lean"])
kinetic_text = read(project / "parts/research_dynamics.texinc")
kinetic_proof = next(b[0] for b in checker.PROOF_BLOCK.finditer(kinetic_text)
                     if r"\label{thm:research-kinetic-entropy}" in b[0])
assert all(term in kinetic_proof for term in
           (r"\epsilon_\delta=o(\delta)", r"\beta<1/2", r"\lambda b_a/\delta", "零场", "生成树", "硬球相流", "质量亏损"))
registered = list(maps.values())
layered = checker.check_layered_status(registered, checker.read_lean_declarations(project))
assert len(layered) == 45
# Cross-check the current subject inventory against the mathematical and instance records.
for n in (2, 8, 12, 13, 16, 18, 19, 20, 23, 24, 25, 26, 27, 42):
    assert subjects[n]["layered_status"]["open_logical_obligations"], (n, "missing mathematical obligation")
for n in (6, 10, 15, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 43, 44):
    scope = subjects[n]["layered_status"]
    assert not scope["open_logical_obligations"] and scope["cross_validation_status"]["requirements"], n
search = subjects[28]["layered_status"]
assert not search["open_logical_obligations"] and "超时" in search["implementation_status"]
boundary = subjects[20]["layered_status"]
assert boundary["discharged_premises"] == {
    "lean": ["GAlgebra.Research.coercive_step"],
    "tex": ["thm:research-boundary", "thm:research-metric-boundary"],
}
assert all(name in " ".join(boundary["given_premises"]) for name in ("coercive", "bounded", "positive"))
pnp, pnp_steps = checker.pnp_obligation(registered, checker.manuscript_locations(registered, project), project)
result = {"baseline": baseline[1],
          "project_obligations": [{**pnp, "steps": [r["label"] for r in pnp_steps]}],
          "mother_count": len(subjects) + 1,
          "layered_status_count": len(layered),
          "layered_original_status": {r.get("mother", "PNP"): r["layered_status"]["original_status"] for r in layered},
          "acceptance": (checker.READBACK_PRINCIPLE + "在原题的基础和假设内证得覆盖完整量词的母体见证 π，"
                         "在同一输入上施用已证正向回读 D，原命题即在 D(π) 处证毕。"
                         "双向等价按两个方向的证明结项，充分回读按所证蕴含结项，精确读数按适用域内的等式结项。"),
          "counts": dict(counts), "mappings": len(maps), "declarations": len(decls),
          "verified_input_hashes": len(checksums), "pdf_sha256": digest, "rows": out_rows,
          "family_catalog": [{"family": family, "subjects": [
              {"id": n, "name": name, "individually_registered": n in subjects} for n, name in members.items()
          ]} for family, members in families],
          "research_families": research, "intrinsic_event_counts": dict(native_types),
          "finite_event_models": {n: count for n, (count, _) in models.items()},
          "events_requiring_protocol_and_atoms": conditional_ids,
          "intrinsic_readback_kinds": dict(native_kinds), "intrinsic_event_theorem": event["label"],
          "physics_event_theorem": physics_event["label"],
          "additional_event_theorem": remaining_event["label"],
          "kinetic_supplement": {"label": kinetic["label"], "lean": kinetic["lean"],
                                 "preparation": "零宏观场，合法近 Maxwell 制备，相对扰动的一致范数为 o(δ)。",
                                 "scope": "全部粒子时间上的加权总变差界；在原幂指数域内，联合极限恰在 β<1/2 成立。"}}
if args.receipt:
    args.receipt.write_bytes((json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode())
print(f"14 manuscript entries: {counts[eq]} equivalences, {counts[impl]} implications, {counts[exact]} exact readout. Verified {len(checksums)} input hashes and {len(decls)} declarations.")
print(f"{len(research)} individually scoped subjects in all {len(families)} research families; "
      f"{len(subjects.keys() - {8, 26})} additional subject IDs relative to the original fourteen obligations.")
print(f"PNP: {pnp['statement']}, {pnp['status']}; {len(pnp_steps)} derivation steps under one parent. "
      f"{len(subjects)} source subjects plus one project obligation.")
print(f"{len(native)} subjects with {native_types.total()} native event registrations: "
      f"{native_types['A']} inverse, {native_types['B']} drift, {native_types['AB']} joint, {native_types['C']} feedback.")
print(f"{model_count} finite model receipts across {len(models)} subjects; "
      f"{len(conditional_ids)} further events require the registered protocol and signed observations.")
