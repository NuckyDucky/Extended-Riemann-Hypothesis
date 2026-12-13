"""Authenticate all prior packet receipts; repair only the remaining 23 edges.

Original targets and both previous waves remain immutable. The common queue
runner still performs compilation, exact-object replay, dense axiom audit,
and evidence preservation. Supporting lemmas never close a broader edge.
"""
from __future__ import annotations

import argparse
import copy
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

import replay_overlaps as prior

HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE / "third-pass-frontier.json").read_text())
ZP = "ZilberPinkConjecture"
ZH = "ZilberPinkHeights"
SC = "SzpiroConjecture"
SS = "SzpiroConjectureSharp"
KOD = "Corollaries.ConductorCount"
BLH = "BombieriLangHeights"
BLS = "BombieriLangHypersurface"
BL = "BombieriLangConjecture"
EM = "EffectiveMordellSharp"
ABC = "AbcInequalityRelative"
SM = "SharpMordellConjecture"
L = ZP + ".PureShimura"
R = ZH + ".PureShimura"
ML = ZP + ".MixedShimura"
MR = ZH + ".MixedShimura"
C = SC + "." + KOD
D = SS + "." + KOD
LATTICE = "(FormalTargetResearch.lieLatticeEquiv n L0)"
DATUM = "(FormalTargetResearch.mixedDatumEquiv n D)"
PB = f"(n : ℕ) (L0 : {L}.LieLattice n) (u : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))"
MB = f"(n : ℕ) (D : {ML}.Datum n) (u : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))"
PW = "(V : Set (Fin n → ℝ))"

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def load(z, name):
    return json.loads(z.read(name))

def github_get(url, dest):
    token = os.environ["GH_TOKEN"]
    subprocess.run(["curl", "--fail", "--location", "--retry", "3",
                    "-H", "Authorization: Bearer " + token,
                    "-H", "Accept: application/vnd.github+json",
                    url, "-o", str(dest)], check=True, stdout=subprocess.DEVNULL)

def authenticate(out):
    out.mkdir(parents=True, exist_ok=False)
    api = os.environ["GITHUB_API_URL"] + "/repos/" + os.environ["GITHUB_REPOSITORY"] + "/actions"
    github_get(api + "/runs/" + str(PIN["priorRun"]), out / "run.json")
    github_get(api + "/runs/" + str(PIN["priorRun"]) + "/artifacts?per_page=100", out / "artifacts.json")
    run = json.loads((out / "run.json").read_text())
    arts = json.loads((out / "artifacts.json").read_text())
    need(run["id"] == PIN["priorRun"] and run["head_sha"] == PIN["priorControlCommit"]
         and run["status"] == "completed" and run["conclusion"] == "success",
         "Prior queue source or terminal verdict differs")
    need(arts["total_count"] == len(PIN["artifacts"]) == 25, "Prior artifact coverage differs")
    original = out / "original.zip"
    github_get(api + "/artifacts/" + str(prior.ARTIFACT) + "/zip", original)
    need(prior.digest(original) == PIN["priorWave"]["sha256"] == prior.ARTIFACT_SHA,
         "Original overlap bytes differ")
    with zipfile.ZipFile(original) as z:
        old = [e for e in load(z, "overlap-edges.json") if e["status"] == "unresolved"]
    by_id = {e["id"]: e for e in old}
    need(len(by_id) == len(old) == PIN["originalUnresolved"] == 101, "Original unresolved inventory differs")
    seen = {}
    checked = []
    remaining = []
    queue = None
    receipts = []
    for pin in PIN["artifacts"]:
        matches = [a for a in arts["artifacts"] if a["id"] == pin["id"]]
        need(len(matches) == 1, "Missing packet artifact")
        a = matches[0]
        need(a["name"] == pin["name"] and not a["expired"] and a["size_in_bytes"] == pin["bytes"]
             and a["digest"] == "sha256:" + pin["sha256"]
             and a["workflow_run"]["id"] == PIN["priorRun"]
             and a["workflow_run"]["head_sha"] == PIN["priorControlCommit"], "Packet metadata differs")
        path = out / ("packet-" + str(pin["packet"]) + ".zip")
        github_get(api + "/artifacts/" + str(pin["id"]) + "/zip", path)
        need(path.stat().st_size == pin["bytes"] and prior.digest(path) == pin["sha256"],
             "Packet archive bytes differ")
        with zipfile.ZipFile(path) as z:
            prior.inventory(z)
            receipt = load(z, "packet.json")
            q = load(z, "queue-inventory.json")
            if queue is None:
                queue = q
            need(q == queue and len(q) == 101, "Prior packets disagree about queue")
            need(receipt["schema"] == "erh-second-pass-packet-v1"
                 and receipt["controlCommit"] == PIN["priorControlCommit"]
                 and receipt["priorRun"] == prior.RUN and receipt["priorArtifactSha256"] == prior.ARTIFACT_SHA
                 and receipt["packet"] == pin["packet"] and receipt["packets"] == 25
                 and receipt["packetComplete"] and receipt["allPlannedEdgesAttempted"]
                 and receipt["allPriorObjectsUnchanged"] and receipt["proofAcceptanceIssued"] is False,
                 "Incomplete or mismatched previous packet")
            planned = [e["edgeId"] for e in q if e["packet"] == pin["packet"]]
            need(planned == receipt["plannedEdges"] == [e["edgeId"] for e in receipt["edges"]],
                 "Prior packet planned coverage differs")
            n = 0
            for e in receipt["edges"]:
                eid = e["edgeId"]
                need(eid in by_id and eid not in seen, "Duplicate or foreign prior edge")
                ref = by_id[eid]
                need(e["left"] == ref["left"]["name"] and e["right"] == ref["right"]["name"],
                     "Original declaration identity changed")
                seen[eid] = pin["packet"]
                for at in e["attempts"]:
                    src = z.read("generated/" + at["module"] + ".lean")
                    need(prior.sha(src) == at["sourceSha256"], "Prior candidate source digest differs")
                    need(prior.sha(z.read(at["compile"]["log"])) == at["compile"]["logSha256"],
                         "Prior compiler log digest differs")
                    if at.get("independentlyReplayed"):
                        need(prior.sha(z.read(at["replay"]["log"])) == at["replay"]["logSha256"],
                             "Prior replay log digest differs")
                actual = [at["relation"] for at in e["attempts"] if at["scopedCandidateChecked"]]
                need(actual == e["checkedRelations"], "Prior scoped verdict differs")
                if actual:
                    need(receipt["denseAuditPassed"], "Checked edge lacks dense audit")
                    n += 1
                    checked.append(eid)
                else:
                    remaining.append({"edgeId":eid,"priorPacket":pin["packet"],"left":e["left"],"right":e["right"],
                                      "attempts":e["attempts"]})
            need(n == receipt["checkedEdgeCount"] and len(planned)-n == receipt["unresolvedEdgeCount"],
                 "Prior packet count differs")
            receipts.append({"packet":pin["packet"],"artifact":pin["id"],"sha256":pin["sha256"],
                             "checked":n,"unresolved":len(planned)-n})
        # Keep the authenticated source receipt in the gate, not 25 duplicate ZIPs.
        path.unlink()
    original.unlink()
    need(set(seen) == set(by_id) and len(checked) == PIN["previouslyChecked"] == 78
         and len(remaining) == PIN["remaining"] == 23, "Prior wave partition differs")
    expected = {(r["edgeId"],r["priorPacket"]) for r in PIN["remainingEdges"]}
    need({(r["edgeId"],r["priorPacket"]) for r in remaining} == expected,
         "Remaining edge list differs from inspected receipts")
    by_remaining = {r["edgeId"]:r for r in remaining}
    result = {"schema":"erh-authenticated-third-pass-frontier-v1","controlCommit":os.environ["GITHUB_SHA"],
              "priorRun":PIN["priorRun"],"priorControlCommit":PIN["priorControlCommit"],
              "originalUnresolved":101,"previouslyChecked":78,"remaining":23,
              "checkedEdgeIds":sorted(checked),"packetReceipts":receipts,
              "remainingEdges":[by_remaining[r["edgeId"]] for r in PIN["remainingEdges"]],
              "proofAcceptanceIssued":False}
    prior.save(out / "frontier-receipt.json", result)
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            stream.write("sha256=" + prior.digest(out / "frontier-receipt.json") + "\n")
    print("AUTHENTICATED_THIRD_PASS_FRONTIER", len(checked), len(remaining), flush=True)

def select_frontier(path, sha, edges, control):
    need(sha and prior.digest(path) == sha, "Frontier gate output hash differs")
    q = json.loads(path.read_text())
    need(q["schema"] == "erh-authenticated-third-pass-frontier-v1" and q["controlCommit"] == control
         and q["priorRun"] == PIN["priorRun"] and q["priorControlCommit"] == PIN["priorControlCommit"]
         and q["proofAcceptanceIssued"] is False, "Wrong frontier gate")
    by = {e["id"]: e for e in edges}
    ids = [e["edgeId"] for e in q["remainingEdges"]]
    need(ids == [e["edgeId"] for e in PIN["remainingEdges"]] and len(set(ids)) == 23
         and set(ids).isdisjoint(q["checkedEdgeIds"])
         and set(ids) | set(q["checkedEdgeIds"]) == set(by)
         and len(q["checkedEdgeIds"]) == 78, "Frontier no longer partitions original edges")
    for e in q["remainingEdges"]:
        need(e["left"] == by[e["edgeId"]]["left"]["name"] and e["right"] == by[e["edgeId"]]["right"]["name"],
             "Frontier declaration changed")
    return [by[eid] for eid in ids]

def attempt(imports, label, params, relation, proof, helpers=(), closes=True):
    return {"imports":sorted(set(imports)), "strategy":label, "parameters":params,
            "relation":relation,"proof":proof,"helpers":list(helpers),"closesEdge":closes}

def pure_helpers(which):
    form = f"""theorem pureFormTransport {PB} (k : ℕ) (f : {L}.FrameMatrix L0 u → ℂ) :
    {L}.IsForm L0 u Γ k f ↔ {R}.IsForm {LATTICE} u Γ k f := by
  constructor
  · intro h
    exact ⟨h.holo, h.wt, h.inv, h.bdd⟩
  · intro h
    exact ⟨h.holo, h.wt, h.inv, h.bdd⟩"""
    closed = f"""theorem pureClosedTransport {PB} {PW} :
    {L}.Closed L0 u Γ V = {R}.Closed {LATTICE} u Γ V := by
  apply propext
  constructor
  · rintro ⟨T, hT, hV⟩
    refine ⟨T, ?_, hV⟩
    intro f hf
    obtain ⟨k, hk⟩ := hT f hf
    exact ⟨k, (pureFormTransport n L0 u Γ k f).mp hk⟩
  · rintro ⟨T, hT, hV⟩
    refine ⟨T, ?_, hV⟩
    intro f hf
    obtain ⟨k, hk⟩ := hT f hf
    exact ⟨k, (pureFormTransport n L0 u Γ k f).mpr hk⟩"""
    sub = f"""theorem pureSubvarietyTransport {PB} {PW} :
    {L}.Subvariety L0 u Γ V = {R}.Subvariety {LATTICE} u Γ V := by
  unfold {L}.Subvariety {R}.Subvariety
  simp only [pureClosedTransport]"""
    chains = f"""theorem pureChainsTransport {PB} {PW} :
    {L}.chains L0 u Γ V = {R}.chains {LATTICE} u Γ V := by
  unfold {L}.chains {R}.chains
  simp only [pureSubvarietyTransport]"""
    dimension = f"""theorem pureDimensionTransport {PB} {PW} :
    {L}.krullDimension L0 u Γ V = {R}.krullDimension {LATTICE} u Γ V := by
  unfold {L}.krullDimension {R}.krullDimension
  rw [pureChainsTransport]"""
    special = f"""theorem pureSpecialTransport {PB} {PW} :
    {L}.Special L0 u Γ V = {R}.Special {LATTICE} u Γ V := by rfl"""
    defect = f"""theorem pureDefectTransport {PB} {PW} :
    {L}.defect L0 u Γ V = {R}.defect {LATTICE} u Γ V := by
  unfold {L}.defect {R}.defect
  simp only [pureSpecialTransport, pureDimensionTransport]"""
    hs = [form,closed,sub,chains,dimension,special,defect]
    counts = {"Closed":2,"Subvariety":3,"chains":4,"krullDimension":5,"defect":7,"Optimal":7,"Comp":3}
    return hs[:counts[which]]

def mixed_helpers():
    form = f"""theorem mixedFormTransport {MB} (k : ℕ) (ch : Fin n → ℚ)
    (f : {ML}.FrameMatrix D u → ℂ) :
    {ML}.IsForm D u Γ k ch f ↔ {MR}.IsForm {DATUM} u Γ k ch f := by
  constructor
  · intro h
    exact ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩
  · intro h
    exact ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩"""
    forms = f"""theorem mixedFormsTransport {MB} :
    {ML}.forms D u Γ = {MR}.forms {DATUM} u Γ := by
  apply Set.ext
  intro F
  constructor
  · rintro ⟨k, s, f, hf, hz⟩
    refine ⟨k, s, f, ?_, hz⟩
    intro ch hc
    exact ⟨(mixedFormTransport n D u Γ k ch (f ch)).mp (hf ch hc).1, (hf ch hc).2⟩
  · rintro ⟨k, s, f, hf, hz⟩
    refine ⟨k, s, f, ?_, hz⟩
    intro ch hc
    exact ⟨(mixedFormTransport n D u Γ k ch (f ch)).mpr (hf ch hc).1, (hf ch hc).2⟩"""
    return [form,forms]

def kodaira_helpers(base, count):
    whole = base["helpers"][0]
    pieces = re.split(r"\n\ntheorem ", whole)
    need(len(pieces) == 4, "Prior shared Kodaira helper inventory changed")
    pieces = [pieces[0]] + ["theorem " + p for p in pieces[1:]]
    old = "  cases κ <;> rfl"
    need(old in pieces[0], "Original typeIStar failure source changed")
    pieces[0] = pieces[0].replace(old, """  cases κ with
  | typeI n => rfl
  | typeII => rfl
  | typeIII => rfl
  | typeIV => rfl
  | typeIStar n => cases n <;> rfl
  | typeIVStar => rfl
  | typeIIIStar => rfl
  | typeIIStar => rfl""")
    return pieces[:count]

def field_candidates(edge):
    imports = ["FormalTargets."+SC,"FormalTargets."+SS]
    weak = SC+".Corollaries.szpiroFieldSharpConst "+SC+".Arithmetic.ExplicitConstantsForm.sharpConstant"
    bound = "(fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72)"
    helper = f"""theorem szpiroBoundMonotone (A B : ℕ → ℕ → ℕ) (hAB : ∀ d m, A d m ≤ B d m)
    (h : {SS}.Corollaries.SzpiroFieldSharpWith A) :
    {SC}.Corollaries.SzpiroFieldSharpWith B := by
  intro d m F _ _ hd W hW
  have hcast : (A d m : ℝ) ≤ (B d m : ℝ) := by exact_mod_cast hAB d m
  exact (h d m F hd W hW).trans (add_le_add_left hcast _)

theorem field_of_bound (hC : ∀ d m : ℕ, {bound} d m ≤ {weak} d m) :
    {SS}.OverField → {SC}.OverField := by
  intro h
  exact szpiroBoundMonotone _ _ hC (h _ rfl).1"""
    # The explicit constant comparison is genuine mathematical work, not
    # an assumption relabelled as a complete OverField proof.
    numeric = f"""private theorem factPowBound (n x : ℕ) (h : n ≤ x) : n.factorial ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc
      (n + 1) * n.factorial ≤ x * x ^ n := Nat.mul_le_mul h (ih (by omega))
      _ = x ^ n * x := Nat.mul_comm _ _

private theorem linExp (x : ℕ) (hx : 4 ≤ x) : 3 * x + 1 ≤ 2 ^ x := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h : 4 ≤ x
    · have h' := ih h
      rw [pow_succ]
      omega
    · have h' : x = 3 := by omega
      subst x
      decide

private theorem twoPowGE (x : ℕ) : x ≤ 2 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ) ^ x := by positivity
    omega

private theorem towerMono (x : ℕ) : Monotone (fun h => {SC}.AbcStatement.tower h x) := by
  apply monotone_nat_of_le_succ
  intro h
  change {SC}.AbcStatement.tower h x ≤ 2 ^ {SC}.AbcStatement.tower h x
  exact twoPowGE _

theorem sharpConstantComparison (d m : ℕ) : {bound} d m ≤ {weak} d m := by
  let x := d + 36 * m + 40
  have hx : 40 ≤ x := by dsimp [x]; omega
  have hd : d + 3 ≤ x := by dsimp [x]; omega
  have hm : 36 * m + 42 ≤ 2 ^ x := by
    have h := linExp x (by omega)
    dsimp [x] at *
    omega
  have hlin := linExp x (by omega)
  have hbase : x ≤ 2 ^ x := by omega
  have hfac : (d+3).factorial ≤ x ^ x := (factPowBound (d+3) x hd).trans (by gcongr)
  have h160 : 160 ≤ (2:ℕ)^x := by
    calc
      160 ≤ 2 ^ (8:ℕ) := by decide
      _ ≤ 2 ^ x := by gcongr; omega
  have htwo : 2 ≤ (2:ℕ)^x := by omega
  have hA : (d+3).factorial ^ 160 * (36*m+42)^2 ≤ 2 ^ (160*x*x + 2*x) := by
    calc
      _ ≤ (x^x)^160 * (2^x)^2 := by gcongr
      _ ≤ ((2^x)^x)^160 * (2^x)^2 := by gcongr
      _ = _ := by simp only [← pow_mul, ← pow_add]; congr 1 <;> ring
  have ht : 1 ≤ (2:ℕ)^x := by positivity
  have hp : (2^x)*(2^x) ≤ (2^x)*(2^x)*(2^x) := by
    calc
      _ = ((2^x)*(2^x))*1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have hb : 160*x*x+2*x ≤ 2^(3*x+1) := by
    calc
      _ ≤ (2^x)*(2^x)*(2^x)+(2^x)*(2^x) := by gcongr
      _ ≤ (2^x)*(2^x)*(2^x)+(2^x)*(2^x)*(2^x) := Nat.add_le_add_left hp _
      _ = 2^1 * ((2^x)*(2^x)*(2^x)) := by ring
      _ = _ := by simp only [← pow_add]; congr 1 <;> omega
  have hc : 160*x*x+2*x ≤ 2^(2^x) := hb.trans (by gcongr)
  have hbig : (d+3).factorial ^ 160 * (36*m+42)^2 ≤ 2^(2^(2^x)) := hA.trans (by gcongr)
  have hpow : 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) ≤ {SC}.AbcStatement.tower 5 x := by
    change 2 ^ (2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2)) ≤ 2^(2^(2^(2^(2^x))))
    gcongr
  have hheight : {SC}.AbcStatement.tower 5 x ≤ {SC}.AbcStatement.tower (100 * (d + 1)) x := towerMono x (by omega)
  unfold {SC}.Corollaries.szpiroFieldSharpConst {SC}.Arithmetic.ExplicitConstantsForm.sharpConstant {SC}.Corollaries.szpiroIndex
  change 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 ≤ 7 * {SC}.AbcStatement.tower (100 * (d + 1)) x + 72
  gcongr
  exact hpow.trans hheight"""
    return [
        attempt(imports,"exact constant domination and field implication","",SS+".OverField → "+SC+".OverField",
                "by exact field_of_bound sharpConstantComparison",[helper,numeric]),
        attempt(imports,"supporting field-bound monotonicity (constant comparison remains)",
                f"(hC : ∀ d m : ℕ, {bound} d m ≤ {weak} d m)",SS+".OverField → "+SC+".OverField",
                "by exact field_of_bound hC",[helper],False),
    ]

def broader_support(edge):
    a,b=edge["left"]["root"],edge["right"]["root"]
    imports=["FormalTargets."+a,"FormalTargets."+b]
    suffix=edge["left"]["name"][len(a)+1:]
    if suffix=="WithForms":
        hs=BLS+".Arithmetic.VojtaInequality.SchemeSetting"
        ht=BLH+".Arithmetic.VojtaInequality.SchemeSetting"
        params=f"(k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (t : Fin n → K) (f : Fin (n+1) → K) (htr : {ht}.HasTrdeg k K n) (h : {hs}.BigDivisorial k m t f)"
        proof=f"""by
  refine ⟨htr, m, (fun i => f i • (PiTensorProduct.tprod K fun _ : Fin m => {hs}.wedgeD k n t : {hs}.PluriForm k K n m)), ?_⟩
  exact h"""
        return [attempt(imports,"support: big divisorial witness transports to general type",params,
                        ht+".IsGeneralType k K n",proof,closes=False)]
    if suffix=="FromEquations":
        # A concrete hypersurface certificate yields the qualitative
        # non-density interface of the original projective variety.
        imports += ["Exploratory.ProjectiveVarietyTransfer","FormalTargets."+BL]
        v=BL+".Arithmetic.VojtaInequality.SchemeSetting.ProjVariety"
        h=BLS+".Arithmetic.VojtaInequality.SchemeSetting.ProjVariety"
        params=f"(k F : Type) [Field k] [Field F] [Algebra k F] (V : {v} k) (Ψ : MvPolynomial (Fin (V.M+1)) ℤ) (e : ℕ) (hhom : (MvPolynomial.map (Int.castRingHom k) Ψ).IsHomogeneous e) (hne : MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal) (hz : ∀ x : Fin (V.M+1) → F, {h}.IsPoint (FormalTargetResearch.projectiveVarietyEquiv k V) x → aeval x Ψ = 0)"
        proof="""by
  refine ⟨MvPolynomial.map (Int.castRingHom k) Ψ, e, hhom, hne, ?_⟩
  intro x hx
  have h := hz x hx
  first
  | simpa using h
  | simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using h
  | rw [MvPolynomial.aeval_map_algebraMap]; exact h"""
        return [attempt(imports,"support: transport a homogeneous hypersurface certificate to non-density",
                        params,v+".PointsNotDense V F",proof,closes=False)]
    if suffix=="AckermannBounds":
        q=SM+".Arithmetic.SmoothCurve.SharpMordellWith"
        params=f"(G G' : ℕ → ℕ) (hGG : ∀ s, G s ≤ G' s) (h : {q} G)"
        proof="""by
  intro genus n hn hgen H hPsi
  obtain ⟨c, hc⟩ := h genus n hn hgen H hPsi
  refine ⟨c, ?_⟩
  intro s F _ _ hs hsize P hpg hpdeg
  have hh := hc s F hs hsize P hpg hpdeg
  have hcast : (G s : ℝ) ≤ (G' s : ℝ) := by exact_mod_cast hGG s
  linarith"""
        return [attempt(imports,"support: monotonic replacement of Sharp Mordell quantitative bounds",
                        params,q+" G'",proof,closes=False)]
    if suffix=="AllDegrees":
        I=EM+".Arithmetic.IntegralPoints"
        P=EM+".Arithmetic.PlaneModel"
        h=f"""theorem typeLargeHeight (G : MvPolynomial (Fin 2) {P}.AlgebraicNumbers)
    (g n : ℕ) (h : {I}.Type' G g n) (hg : 2 ≤ g) :
    {P}.HasLargeHeight G := by
  rcases h with ⟨hG, Ω, instF, instA, x, y, hx, hxy, hzero, hgenus, hcount⟩
  exact ⟨hG, Ω, instF, instA, x, y, g, hx, hxy, hzero, hg, hgenus⟩"""
        params=f"(hM : {I}.AllDegrees.Mordell) (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* {P}.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (H : ℝ) (hdeg : G.totalDegree ≤ δ) (ht : {I}.Type' (map i G) g n) (hg : 2 ≤ g) (hc : ∀ m, {ABC}.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) (P0 : Fin 2 → K) (hp : eval P0 G = 0) (j : Fin 2)"
        relation=f"{ABC}.AbcStatement.absoluteLogHeight (P0 j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + {I}.AllDegrees.fieldTerm K)"
        proof="by\n  exact hM δ K i G H hdeg (typeLargeHeight (map i G) g n ht hg) hc P0 hp j"
        return [attempt(imports,"support: genus-two integral-point data feeds the Mordell bound with ABC height normalization",
                        params,relation,proof,[h],False)]
    raise ValueError("Unexpected deeper relationship: " + suffix)

def candidate(edge, previous):
    a,b=edge["left"]["root"],edge["right"]["root"]
    suffix=edge["left"]["name"][len(a)+1:]
    d=suffix.split(".")[-1]
    if suffix=="OverField":
        return field_candidates(edge)
    if suffix in {"WithForms","FromEquations","AckermannBounds","AllDegrees"}:
        return broader_support(edge)
    base=copy.deepcopy(previous(edge)[0])
    base["strategy"]="third-pass targeted repair: "+d
    base["closesEdge"]=True
    if d in {"IsAut","galoisAct"}:
        # Greek gamma is parsed as notation in the old open scopes.
        for field in ("parameters","relation","proof"):
            base[field]=base[field].replace("γ","g0")
        return [base]
    if a==ZP and b==ZH:
        if suffix.startswith("PureShimura"):
            base["helpers"]=pure_helpers(d)
            proofs={
                "Closed":"by exact pureClosedTransport n L0 u Γ V",
                "Subvariety":"by exact pureSubvarietyTransport n L0 u Γ V",
                "chains":"by exact pureChainsTransport n L0 u Γ V",
                "krullDimension":"by exact pureDimensionTransport n L0 u Γ V",
                "defect":"by exact pureDefectTransport n L0 u Γ V",
                "Optimal":f"by\n  unfold {L}.Optimal {R}.Optimal\n  simp only [pureSubvarietyTransport, pureDefectTransport]",
                "Comp":f"by\n  unfold {ZP}.PureShimuraBounds.Comp {ZH}.PureShimuraBounds.Comp\n  simp only [pureSubvarietyTransport]",
            }
            base["proof"]=proofs[d]
        elif d=="forms":
            base["helpers"]=mixed_helpers()
            base["proof"]="by exact mixedFormsTransport n D u Γ"
        elif d=="OptimalWithin":
            base["helpers"]=mixed_helpers()
            base["proof"]=f"by\n  unfold {ZP}.MixedShimuraBounds.OptimalWithin {ZH}.MixedShimuraBounds.OptimalWithin\n  rw [mixedFormsTransport]\n  try rfl"
        else:
            raise ValueError("Unclassified Shimura edge "+suffix)
        return [base]
    if a==SC and b==SS:
        if d=="componentCount":
            base["helpers"]=[]
            base["proof"]="by exact (FormalTargetResearch.kodaira_component_count κ).symm"
        elif d in {"IsTateForm","oggValues","conductorExponent","conductor"}:
            base["helpers"]=kodaira_helpers(base,{"IsTateForm":1,"oggValues":2,"conductorExponent":3,"conductor":4}[d])
        elif d=="OverRationals":
            base["helpers"]=kodaira_helpers(base,4)
            base["helpers"].append(f"""theorem sizeRootTransport (e K : ℝ) (N : ℕ) :
    {SC}.Corollaries.sizeRoot e K N = {SS}.Corollaries.sizeRoot e K N := by rfl

theorem integerConstantTransport (n : ℕ) :
    {SC}.Arithmetic.ExplicitConstantsForm.integerConstant n = {SS}.Arithmetic.ExplicitConstantsForm.integerConstant n := by
  unfold {SC}.Arithmetic.ExplicitConstantsForm.integerConstant {SS}.Arithmetic.ExplicitConstantsForm.integerConstant
  rw [← FormalTargetResearch.tower_eq_{SC}, ← FormalTargetResearch.tower_eq_{SS}]""")
            base["proof"]=f"""by
  intro h n W hΔ hW B hB
  have h' := h n W hΔ hW B (by
    simpa only [sizeRootTransport, integerConstantTransport, conductorTransport] using hB)
  exact h'.1"""
        else:
            raise ValueError("Unclassified Szpiro edge "+suffix)
        return [base]
    raise ValueError("Unclassified frontier edge: "+edge["id"])

def aggregate(receipt_path, sha, directory, out):
    q=json.loads(receipt_path.read_text())
    need(sha and prior.digest(receipt_path)==sha and q["controlCommit"]==os.environ["GITHUB_SHA"],
         "Frontier gate hash or control revision differs")
    expected=[e["edgeId"] for e in q["remainingEdges"]]
    checked=[]; supporting=[]; unresolved=[]; errors=[]; receipts=[]
    for i,eid in enumerate(expected):
        path=directory / ("erh-third-pass-packet-"+os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"]+"-"+str(i)) / "packet.json"
        if not path.is_file():
            errors.append({"packet":i,"edge":eid,"reason":"missing packet receipt"})
            unresolved.append(eid)
            continue
        p=json.loads(path.read_text())
        valid=(p.get("wave")=="third-pass-frontier" and p.get("controlCommit")==q["controlCommit"]
               and p.get("frontierReceiptSha256")==sha and p.get("packet")==i and p.get("packets")==23
               and p.get("proofAcceptanceIssued") is False and p.get("packetComplete") is True
               and p.get("allPriorObjectsUnchanged") is True and p.get("plannedEdges")==[eid]
               and [e["edgeId"] for e in p.get("edges",[])]==[eid])
        if not valid:
            errors.append({"packet":i,"edge":eid,"reason":"incomplete or mismatched packet"})
            unresolved.append(eid)
            continue
        e=p["edges"][0]
        relations=[a["relation"] for a in e["attempts"] if a.get("scopedCandidateChecked") and a.get("closesEdge")]
        help_relations=[a["relation"] for a in e["attempts"] if a.get("scopedCandidateChecked") and not a.get("closesEdge")]
        need(relations==e["checkedRelations"] and help_relations==e["checkedSupportingRelations"],
             "Packet scoped result accounting differs")
        need(not (relations or help_relations) or p["denseAuditPassed"], "Candidate lacks dense audit")
        if relations:
            checked.append(eid)
        else:
            unresolved.append(eid)
        if help_relations:
            supporting.append({"edgeId":eid,"relations":help_relations})
        receipts.append({"packet":i,"edgeId":eid,"receiptSha256":prior.digest(path),"relations":relations})
    result={"schema":"erh-third-pass-summary-v1","controlCommit":q["controlCommit"],
            "frontierReceiptSha256":sha,"checked":len(checked),"unresolved":len(unresolved),
            "checkedEdgeIds":checked,"unresolvedEdgeIds":unresolved,"checkedSupportingRelations":supporting,
            "priorChecked":78,"cumulativeSecondAndThirdPassChecked":78+len(checked),
            "all23PacketsAccountedFor":not errors and len(receipts)==23,
            "packetReceipts":receipts,"executionErrors":errors,"proofAcceptanceIssued":False}
    prior.save(out,result)
    print("THIRD_PASS_SUMMARY",json.dumps(result),flush=True)
    need(result["all23PacketsAccountedFor"], "Incomplete third-pass execution")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    s=p.add_subparsers(dest="cmd",required=True)
    a=s.add_parser("authenticate")
    a.add_argument("--out",type=Path,required=True)
    a=s.add_parser("aggregate")
    a.add_argument("--receipt",type=Path,required=True)
    a.add_argument("--sha256",required=True)
    a.add_argument("--packets",type=Path,required=True)
    a.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    if args.cmd=="authenticate":
        authenticate(args.out)
    else:
        aggregate(args.receipt,args.sha256,args.packets,args.out)
