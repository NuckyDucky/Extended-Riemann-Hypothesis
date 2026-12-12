"""Bounded second-pass work queue for every unresolved exact overlap.

Each packet contains disjoint original edge IDs. Use the authenticated,
independently replayed first-wave objects and existing explicit structure
equivalences. Test pointwise transport rather than treating different
structure types as interchangeable. For genuinely different propositions,
test directional implications separately. Failed attempts remain obligations.
No conjecture statement is admitted or changed.
"""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import traceback

import replay_overlaps as prior
import overlap_diagnostics as controls

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
PACKETS = 25
EXPECTED = 101
REPLAY_RUN = 48051989029
REPLAY_SHA = "a1f6689121e319bfa5d215d8e6807232b0922b6e"
REPLAY_ARTIFACTS = {
    0: (16164396198, "eef00ab1a23472d3292625a21f0aa660a0f9cb3cacbb486c88a4377bee71d82d"),
    1: (16164286310, "83b5ab458c0c303e5cb1854b5070c326943f101fa2b07e0434d63e324926365d"),
    2: (16163233831, "ef0c398f4f4d2c04b40cfd222ce5fcc7ab365693b30d1a2284c537573f705136"),
    3: (16163522823, "3823112abece8bcba6f57a0ca21054300a122ca12ef783350c0e1d0888afcc0a"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HEADER = """set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix Complex NumberField
open IsDedekindDomain Module MvPolynomial MonObj
namespace FormalTargetSecondPass
"""
RFL = "by\n  first\n  | rfl\n  | apply propext; rfl\n  | ext <;> rfl"
CURVE = "Arithmetic.SmoothCurve"
HEIGHT = "Arithmetic.AbelianHeights"
FALTINGS = "AbelianSetting"
PROJ = "Arithmetic.VojtaInequality.SchemeSetting"
SZPIRO = "Corollaries.ConductorCount"
BMY = "BogomolovMiyaokaYau"
HC = "HeightConjecture"
LS = "LangSilvermanConjecture"
EF = "EffectiveFaltings"
EC = "EffectiveFaltingsCosets"
ZP = "ZilberPinkConjecture"
ZH = "ZilberPinkHeights"
SC = "SzpiroConjecture"
SS = "SzpiroConjectureSharp"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def save(path, obj):
    prior.save(path, obj)

def candidate(edge):
    a, b = edge["left"]["root"], edge["right"]["root"]
    l, r = edge["left"]["name"], edge["right"]["name"]
    suffix = l[len(a)+1:]
    need(r[len(b)+1:] == suffix, "The original qualified suffix changed")
    imports = {"FormalTargets."+a, "FormalTargets."+b}
    helpers = []
    attempts = []
    def imp(module):
        imports.add("Exploratory."+module)
    def add(label, params, expr, proof=RFL):
        attempts.append({"strategy": label, "parameters": params,
                         "relation": expr, "proof": proof})
    def equality(label, params, x, y, proof=RFL):
        add(label, params, x+" = "+y, proof)
    def both(params, x, y, proof=RFL):
        add("pointwise transport", params, x+" = "+y, proof)

    # Previously established non-definitional recursive equality, now
    # explicitly linked to the original unresolved whole-function edge.
    if suffix == "AbcStatement.tower" and a == "AbcInequalityFields":
        imp("Tower_"+b)
        equality("reuse exact induction theorem", "", "@"+l, "@"+r,
                 "by exact FormalTargetResearch.tower_eq_"+b)

    elif suffix.startswith(CURVE+".") and a in {BMY,"EffectiveShafarevich","SharpMordellConjecture","UniformMordellCount"}:
        d = suffix.split(".")[-1]
        if d == "UniformPoints":
            imp("UniformMordellTransfer")
            add("reuse shared curve transport", "(G : ℕ → ℕ)",
                l+" G ↔ "+r+" G", "by exact FormalTargetResearch.uniform_points_equivalence G")
        else:
            # All maps are compositions of the retained field-preserving
            # equivalences through the common Bogomolov–Miyaoka–Yau owner.
            for owner in {a,b}-{BMY}:
                imp("Curve_"+owner)
            def transport(F, C):
                x = C if a == BMY else "(FormalTargetResearch.curveEquiv_"+a+" "+F+").symm "+C
                return "("+x+")" if b == BMY else "(FormalTargetResearch.curveEquiv_"+b+" "+F+" ("+x+"))"
            base = "(F : Type) [Field F] (C : "+a+"."+CURVE+" F)"
            cv = transport("F","C")
            x,y = l+" C",r+" "+cv
            if d in {"field","forms","genus","Point"}:
                both(base,x,y)
            elif d == "HasGoodReduction":
                both(base+" (v : ValuationSubring F)",x+" v",y+" v")
            elif d == "IsGoodOutside":
                both("(F : Type) [Field F] [NumberField F] (C : "+a+"."+CURVE+" F) (S : Finset (HeightOneSpectrum (𝓞 F)))",x+" S",y+" S")
            elif d == "IsBaseChange":
                base += " (E : Type) [Field E] [Algebra F E] (D : "+a+"."+CURVE+" E) (p : D.X ⟶ C.X)"
                equality("two-field curve transport",base,
                         "@"+l+" F _ C E _ _ D p",
                         "@"+r+" F _ "+cv+" E _ _ "+transport("E","D")+" p")
            elif d == "mass":
                both(base+" (σ : F →+* ℂ) (m : ℕ) (s t : "+a+"."+CURVE+".field C)",
                     x+" σ m s t",y+" σ m s t")
            elif d == "pluriforms":
                both(base+" (T : Set C.X) (m : ℕ)",x+" T m",y+" T m")

    elif a == HC and b == LS and suffix.startswith(HEIGHT+"."):
        imp("AbelianHeightTransfer")
        L,R = a+"."+HEIGHT,b+"."+HEIGHT
        d = suffix.split(".")[-1]
        av = "FormalTargetResearch.heightAbelianEquiv"
        if ".AbelianVariety." in suffix:
            base = "(F : Type) [Field F] (A : "+L+".AbelianVariety F)"
            t = "("+av+" F A)"
            x,y = l+" A",r+" "+t
            if d in {"functionField","dim"}:
                both(base,x,y)
            elif d == "points":
                both(base+" (R : Type) [CommRing R] (i : F →+* R)",x+" i",y+" i")
            elif d == "pointsMap":
                base += " (R S : Type) [CommRing R] [CommRing S] (i : F →+* R) (j : F →+* S) (f : R →+* S) (h : f.comp i = j)"
                both(base,"@"+l+" F _ A R S _ _ i j f h","@"+r+" F _ "+t+" R S _ _ i j f h")
            else:
                base = "(K : IntermediateField ℚ (AlgebraicClosure ℚ)) (A : "+L+".AbelianVariety K)"
                t = "("+av+" K A)"
                x,y = l+" A",r+" "+t
                if d == "geometricPoints":
                    both(base,x,y)
                elif d == "HasGoodReductionAt":
                    both(base+" (w : HeightOneSpectrum (𝓞 K))",x+" w",y+" w")
                elif d == "galoisAct":
                    both(base+" (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (h : ∀ x : K, γ x = x)",x+" γ h",y+" γ h")
        elif ".TopFormModel." in suffix or d == "DegreeBelow":
            helpers.append(f"""def topFormTransport (F K : Type) [Field F] [Field K] [Algebra F K] (g : ℕ)
    (m : {L}.TopFormModel F K g) : {R}.TopFormModel F K g where
  ring := m.ring
  ring_fg := m.ring_fg
  isFractionRing := m.isFractionRing
  coord := m.coord
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := m.coeff
  coeff_ne_zero := m.coeff_ne_zero""")
            base = "(F K : Type) [Field F] [Field K] [Algebra F K] (g : ℕ) (m : "+L+".TopFormModel F K g)"
            t = "(topFormTransport F K g m)"
            if d == "Regular":
                both(base,l+" m",r+" "+t)
            elif d == "archSqNorm":
                both(base+" (s : F →+* ℂ)",l+" m s",r+" "+t+" s")
            elif d == "formIn":
                both(base+" (F' K' : Type) [Field F'] [Field K'] [Algebra F' K'] [Algebra K K']",l+" m F' K'",r+" "+t+" F' K'")
            elif d == "DegreeBelow":
                base = "(F : Type) [Field F] [NumberField F] (K F' : Type) [Field K] [Algebra F K] [Field F'] [NumberField F'] (g : ℕ) (m : "+L+".TopFormModel F K g) (S : Set F') (B : ℝ)"
                both(base,l+" m S B",r+" "+t+" S B")
        elif ".SmoothModel." in suffix:
            helpers.append(f"""def smoothModelTransport (F : Type) [Field F] (A : {L}.AbelianVariety F)
    (R0 : Type) [CommRing R0] [Algebra R0 F] (N : {L}.Neron.SmoothModel A R0) :
    {R}.Neron.SmoothModel ({av} F A) R0 where
  left := N.left
  hom := N.hom
  smooth := N.smooth
  separated := N.separated
  quasiCompact := N.quasiCompact
  generic := N.generic
  isPullback := N.isPullback""")
            base = "(F : Type) [Field F] (A : "+L+".AbelianVariety F) (R0 : Type) [CommRing R0] [Algebra R0 F] (N : "+L+".Neron.SmoothModel A R0)"
            t = "(smoothModelTransport F A R0 N)"
            if d == "IsNeron":
                both(base,l+" N",r+" "+t)
            elif d == "localRing":
                both(base+" (x : N.left)",l+" N x",r+" "+t+" x")
            elif d == "multipliers":
                both(base+" (g : ℕ) (v : ↥(⋀["+L+".AbelianVariety.functionField A]^g Ω["+L+".AbelianVariety.functionField A⁄F]))",l+" N v",r+" "+t+" v")

    elif a == EF and b in {EC,"TorsionConjecture"}:
        L,R = a+"."+FALTINGS,b+"."+FALTINGS
        d = suffix.split(".")[-1]
        if b == EC:
            imp("FaltingsAbelianTransfer")
            forward = "FormalTargetResearch.faltingsAbelianEquiv"
        else:
            helpers.append(f"""def torsionAbelianTransport (F : Type) [Field F] : {L}.AbelianVariety F ≃ {R}.AbelianVariety F where
  toFun A := {{ toGrp := A.toGrp, proper := A.proper, integral := A.integral }}
  invFun A := {{ toGrp := A.toGrp, proper := A.proper, integral := A.integral }}
  left_inv := by intro A; cases A; rfl
  right_inv := by intro A; cases A; rfl""")
            forward = "torsionAbelianTransport"
        if d == "Point":
            both("(F R0 : Type) [Field F] [CommRing R0] (A : "+L+".AbelianVariety F) (i : F →+* R0)",
                 l+" A i",r+" ("+forward+" F A) i")
        else:
            for name,source,target,eqv in (("chartsForward",L,R,forward+" K A"),
                     ("chartsReverse",R,L,"("+forward+" K).symm A")):
                helpers.append(f"""def {name} (K : {source}.Ground) (A : {source}.AbelianVariety K)
    (m : ℕ) (c : {source}.AbelianVariety.Charts A m) :
    {target}.AbelianVariety.Charts ({eqv}) m where
  domain := c.domain
  ratio := c.ratio
  affine := c.affine
  cover := c.cover
  ratio_self := c.ratio_self
  inf_eq := c.inf_eq
  ratio_mul := c.ratio_mul
  generate := c.generate""")
            if d == "Coordinates":
                base = "(K : "+L+".Ground) (A : "+L+".AbelianVariety K) (m : ℕ) (c : "+L+".AbelianVariety.Charts A m) (P : "+L+".AbelianVariety.Point A (algebraMap K "+L+".Algebraic)) (y : Fin m → "+L+".Algebraic)"
                both(base,l+" c P y",r+" (chartsForward K A m c) P y")
            elif d == "IsLawOn":
                base = "(K : "+L+".Ground) (A : "+L+".AbelianVariety K) (r0 n : ℕ) (c : "+L+".AbelianVariety.Charts A (r0+1)) (X : Set A.X.left) (law : Fin n → Fin (r0+1) → MvPolynomial (Fin (r0+1) ⊕ Fin (r0+1)) K)"
                both(base,l+" c X law",r+" (chartsForward K A (r0+1) c) X law")
            elif d == "AdditionLawsExist":
                add("transport quantified chart witnesses","",l+" ↔ "+r,
                    "by\n  constructor\n  · intro h K _ A n c X hX\n    exact h K (("+forward+" K).symm A) n (chartsReverse K A (n+1) c) X hX\n  · intro h K _ A n c X hX\n    exact h K ("+forward+" K A) n (chartsForward K A (n+1) c) X hX")
            elif d == "OffCosetsWith":
                add("transport quantified subgroup and chart witnesses","(a0 : ℕ → ℕ) (B : ℕ → ℕ → ℕ)",l+" a0 B ↔ "+r+" a0 B",
                    "by\n  constructor\n  · intro h g K _ A n c X m k σ law\n    exact h g K (("+forward+" K).symm A) n (chartsReverse K A (n+1) c) X m k σ law\n  · intro h g K _ A n c X m k σ law\n    exact h g K ("+forward+" K A) n (chartsForward K A (n+1) c) X m k σ law")

    elif a == "BombieriLangConjecture" and b == "BombieriLangHypersurface" and suffix.startswith(PROJ+"."):
        imp("ProjectiveVarietyTransfer")
        L = a+"."+PROJ
        d = suffix.split(".")[-1]
        base = "(k : Type) [Field k] (V : "+L+".ProjVariety k)"
        t = "(FormalTargetResearch.projectiveVarietyEquiv k V)"
        x,y = l+" V",r+" "+t
        if d in {"FracField","functionField"}:
            both(base,x,y)
        elif d == "coord":
            both(base+" (i : Fin (V.M+1))",x+" i",y+" i")
        elif d == "IsPoint":
            both(base+" (F : Type) [Field F] [Algebra k F] (x : Fin (V.M+1) → F)",x+" x",y+" x")
        elif d == "indeterminateValues":
            both(base+" (c : k) (j : Fin (V.M+1)) (h : MvPolynomial.X j ∉ V.ideal) (i : Option (Fin (V.M+1)))",
                 "@"+l+" k _ V c j h i","@"+r+" k _ "+t+" c j h i")

    elif a == ZP and b == ZH:
        imp("ShimuraDatumTransfer")
        d = suffix.split(".")[-1]
        mixed = suffix.startswith("MixedShimura")
        lattice = not mixed or d == "gradedPart"
        obj = "L0" if lattice else "D"
        st = "PureShimura.LieLattice" if lattice else "MixedShimura.Datum"
        eqv = "lieLatticeEquiv" if lattice else "mixedDatumEquiv"
        base = "(n : ℕ) ("+obj+" : "+a+"."+st+" n)"
        t = "(FormalTargetResearch."+eqv+" n "+obj+")"
        x,y = "@"+l+" n "+obj,"@"+r+" n "+t
        space = "ℂ" if mixed else "ℝ"
        if d == "gradedPart":
            both(base+" (w : Fin n → ℚ) (R0 : Type) [Field R0] (k : ℕ)",x+" w R0 _ k",y+" w R0 _ k")
        elif d in {"adjointMatrix","killingMatrix"}:
            params = " (R0 : Type) [CommRing R0]"
            args = " R0 _"
            if d == "adjointMatrix":
                params += " (v : Fin n → R0)"
                args += " v"
            both(base+params,x+args,y+args)
        elif d == "periodPoints":
            both(base,x,y)
        elif d == "Pure":
            both(base+" (J : Fin n → ℝ)",x+" J",y+" J")
        elif d == "Small":
            both(base+" (m : ℕ)",x+" m",y+" m")
        elif d == "OrbitEquivalent":
            both(base+" (Γ : Subgroup (GL (Fin n) ℤ)) (u v : Fin n → ℂ)",x+" Γ u v",y+" Γ u v")
        else:
            base += " (u : Fin n → "+space+")"
            x += " u"
            y += " u"
            if d in {"FrameMatrix","complexDimension","hermitianDomain"}:
                both(base,x,y)
            elif d == "IsFrame":
                typ = a+"."+("MixedShimura" if mixed else "PureShimura")+".FrameMatrix"
                both(base+" (v : Fin n → "+space+") (B : "+typ+" "+obj+" u)",x+" v B",y+" v B")
            elif d == "IsAut":
                typ = "Matrix (Fin n) (Fin n) ℝ" if mixed else "GL (Fin n) ℤ"
                both(base+" (γ : "+typ+")",x+" γ",y+" γ")
            elif d == "domain":
                both(base+" (U : Submodule ℚ (Fin n → ℚ))",x+" U",y+" U")
            else:
                base += " (Γ : Subgroup (GL (Fin n) ℤ))"
                x += " Γ"
                y += " Γ"
                if d in {"Arithmetic","forms"}:
                    both(base,x,y)
                elif d == "Index":
                    both(base+" (m : ℕ)",x+" m",y+" m")
                elif d in {"Optimal","Comp","OptimalWithin"}:
                    both(base+" (V W : Set (Fin n → "+space+"))",x+" V W",y+" V W")
                else:
                    both(base+" (V : Set (Fin n → "+space+"))",x+" V",y+" V")

    elif a == SC and b == SS and (suffix.startswith(SZPIRO+".") or suffix == "OverRationals"):
        imp("KodairaTransfer")
        L,R = a+"."+SZPIRO,b+"."+SZPIRO
        d = suffix.split(".")[-1]
        eqv = "FormalTargetResearch.kodairaEquiv"
        helpers.append(f"""theorem tateFormTransport {{p : ℕ}} [Fact (Nat.Prime p)] (W : WeierstrassCurve ℤ_[p])
    (κ : {L}.KodairaSymbol) :
    {L}.IsTateForm W κ ↔ {R}.IsTateForm W ({eqv} κ) := by
  cases κ <;> rfl

theorem oggTransport {{p : ℕ}} [Fact (Nat.Prime p)] (E : WeierstrassCurve ℚ_[p]) :
    {L}.oggValues E = {R}.oggValues E := by
  ext f
  change (∃ W κ, {L}.IsModelOf W E ∧ {L}.IsTateForm W κ ∧ f + {L}.KodairaSymbol.componentCount κ = W.Δ.valuation + 1) ↔
    (∃ W κ, {R}.IsModelOf W E ∧ {R}.IsTateForm W κ ∧ f + {R}.KodairaSymbol.componentCount κ = W.Δ.valuation + 1)
  constructor
  · rintro ⟨W, κ, hW, hT, hc⟩
    refine ⟨W, {eqv} κ, hW, (tateFormTransport W κ).mp hT, ?_⟩
    rw [FormalTargetResearch.kodaira_component_count]
    exact hc
  · rintro ⟨W, κ, hW, hT, hc⟩
    let k := {eqv}.symm κ
    have hk : {eqv} k = κ := Equiv.apply_symm_apply _ _
    refine ⟨W, k, hW, (tateFormTransport W k).mpr (hk.symm ▸ hT), ?_⟩
    have hcount := FormalTargetResearch.kodaira_component_count k
    rw [hk] at hcount
    rw [← hcount]
    exact hc

theorem exponentTransport {{p : ℕ}} [Fact (Nat.Prime p)] (E : WeierstrassCurve ℚ_[p]) :
    {L}.conductorExponent E = {R}.conductorExponent E := by
  unfold {L}.conductorExponent {R}.conductorExponent
  rw [oggTransport E]

theorem conductorTransport (E : WeierstrassCurve ℚ) :
    {L}.conductor E = {R}.conductor E := by
  unfold {L}.conductor {R}.conductor
  simp only [exponentTransport]""")
        if d == "IsTateForm":
            add("Kodaira transport","(p : ℕ) [Fact (Nat.Prime p)] (W : WeierstrassCurve ℤ_[p]) (κ : "+L+".KodairaSymbol)",
                l+" W κ ↔ "+r+" W ("+eqv+" κ)","by exact tateFormTransport W κ")
        elif d == "componentCount":
            both("(κ : "+L+".KodairaSymbol)",l+" κ",r+" ("+eqv+" κ)")
        elif d in {"oggValues","conductorExponent"}:
            h = "oggTransport" if d=="oggValues" else "exponentTransport"
            equality("transport Ogg witnesses","(p : ℕ) [Fact (Nat.Prime p)] (E : WeierstrassCurve ℚ_[p])",l+" E",r+" E","by exact "+h+" E")
        elif d == "conductor":
            equality("transport local exponents","(E : WeierstrassCurve ℚ)",l+" E",r+" E","by exact conductorTransport E")
        elif d == "OverRationals":
            imp("Tower_"+SC)
            imp("Tower_"+SS)
            add("stronger rational bound implies original","",r+" → "+l,
                "by\n  intro h n W hΔ hW B hB\n  have h' := h n W hΔ hW B (by\n    simpa only ["+SC+".Arithmetic.ExplicitConstantsForm.integerConstant, "+SS+".Arithmetic.ExplicitConstantsForm.integerConstant, ← FormalTargetResearch.tower_eq_"+SC+", ← FormalTargetResearch.tower_eq_"+SS+", conductorTransport] using hB)\n  exact h'.1")

    # These same-name propositions are substantively different. Keep
    # each direction separate; do not relabel one as an equivalence.
    if suffix in {"AckermannBounds","AllDegrees","FromEquations","WithForms","OverField","OverRationals"}:
        for left,right,label in ((l,r,"left-to-right"),(r,l,"right-to-left")):
            add("directional obligation "+label,"",left+" → "+right,
                "by\n  intro h\n  unfold "+left+" at h\n  unfold "+right+"\n  first\n  | exact h\n  | tauto")
    if not attempts:
        equality("same-type extensionality probe","","@"+l,"@"+r,
                 "by\n  first\n  | rfl\n  | funext; rfl\n  | apply propext; constructor <;> intro h <;> exact h\n  | simp only ["+l+", "+r+"]")
    for attempt in attempts:
        attempt["imports"] = sorted(imports)
        attempt["helpers"] = list(helpers)
    return attempts

def source(edge, attempt, serial):
    theorem = "edge_"+edge["id"]+"_"+str(serial)
    text = "\n".join("import "+x for x in attempt["imports"])+"\n"+HEADER
    text += "\n\n".join(attempt["helpers"])+"\n"
    text += "theorem "+theorem+" "+attempt["parameters"]+" : "+attempt["relation"]+" := "+attempt["proof"]+"\n"
    text += "#print axioms "+theorem+"\nend FormalTargetSecondPass\n"
    need(not re.search(r"\b(?:sorry|admit|native_decide|axiom)\b",text), "Untrusted proof escape in generated source")
    return theorem,text

def verify_prior_run(path):
    data=json.loads(path.read_text())
    run=data["run"]
    need(run["id"]==REPLAY_RUN and run["head_sha"]==REPLAY_SHA
         and run["status"]=="completed" and run["conclusion"]=="success",
         "Prior independent overlap replay has not passed")
    jobs=data["jobs"]["jobs"]
    need(len(jobs)==4 and all(j["status"]=="completed" and j["conclusion"]=="success" for j in jobs),
         "Not all four original replay shards passed")
    arts=data["artifacts"]["artifacts"]
    for shard,(aid,hash_) in REPLAY_ARTIFACTS.items():
        a=[x for x in arts if x["id"]==aid]
        need(len(a)==1 and a[0]["digest"]=="sha256:"+hash_ and not a[0]["expired"]
             and a[0]["name"]==f"erh-overlap-independent-replay-{REPLAY_RUN}-1-{shard}"
             and a[0]["workflow_run"]["head_sha"]==REPLAY_SHA,
             "Original replay artifact identity differs")

def run(args):
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    repair_mode = args.frontier is not None
    packet_count = 23 if repair_mode else PACKETS
    state={"schema":"erh-second-pass-packet-v1","packet":args.packet,"packets":packet_count,
           "wave":"third-pass-frontier" if repair_mode else "second-pass",
           "priorRun":prior.RUN,"priorReplayRun":REPLAY_RUN,"priorArtifactSha256":prior.ARTIFACT_SHA,
           "controlCommit":prior.git("rev-parse","HEAD").decode().strip(),
           "proofAcceptanceIssued":False,"fullERHAccepted":False,"edges":[]}
    save(out/"packet.json",state)
    try:
        verify_prior_run(args.replay_metadata)
        inputs=out/"inputs"
        inputs.mkdir()
        roots,family,context=prior.verify_archive(args.artifact,args.metadata,inputs)
        edges=[e for e in json.loads((inputs/"overlap-edges.json").read_text()) if e["status"]=="unresolved"]
        need(len(edges)==EXPECTED and len({e["id"] for e in edges})==EXPECTED,"Unresolved edge inventory changed")
        builder = candidate
        if repair_mode:
            import frontier_repairs as repairs
            edges = repairs.select_frontier(args.frontier, args.frontier_sha256, edges, state["controlCommit"])
            builder = lambda edge: repairs.candidate(edge, candidate)
            state["frontierReceiptSha256"] = prior.digest(args.frontier)
        expected = len(edges)
        need(expected == (23 if repair_mode else EXPECTED), "Selected wave coverage differs")
        need(0 <= args.packet < packet_count, "Invalid packet for selected wave")
        plans=[]
        for edge in edges:
            need(re.fullmatch(r"overlap_[0-9a-f]{20}",edge["id"]) is not None,"Unexpected edge identity")
            attempts=builder(edge)
            need(bool(attempts),"No investigation for "+edge["id"])
            for i,attempt in enumerate(attempts):
                source(edge,attempt,i)
            plans.append({"edgeId":edge["id"],"left":edge["left"]["name"],"right":edge["right"]["name"],
                          "packet":len(plans)%packet_count,"strategies":[a["strategy"] for a in attempts]})
        need(sum(sum(p["packet"]==i for p in plans) for i in range(packet_count))==expected,"Packet assignment lost an edge")
        save(out/"queue-inventory.json",plans)
        selected=[(edge,plans[i]) for i,edge in enumerate(edges) if i%packet_count==args.packet]
        need(len(selected) in ((1,) if repair_mode else (4,5)),"Unexpected packet size")
        state["plannedEdges"]=[e["id"] for e,p in selected]
        work=out/"generated"
        work.mkdir()
        objects=out/"candidate-objects"
        objects.mkdir()
        search=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=REPO,text=True).strip()
        env=dict(os.environ,LEAN_PATH=os.pathsep.join((str(objects),str(inputs/"objects"),str(out),search)),
                 LEAN_NUM_THREADS="1")
        def flags():
            snap=controls.resource_snapshot(out)
            need(snap["leanBudgetMiB"]>=controls.MIN_LEAN_MIB and snap["freeDiskMiB"]>=2048,
                 "Measured runner resource gate closed")
            return ["lean","-j1","-M"+str(min(12000,snap["leanBudgetMiB"])),"--tstack=65536"]
        replay=REPO/"verification/stable-prime-horn-all-ranks/ReplayOne.lean"
        auditor=REPO/"verification/full-rebuild/FullRebuildAudit.lean"
        accepted_modules=[]
        for edge,plan in selected:
            entry={**plan,"originalDiagnostic":edge["diagnostic"],"attempts":[],"resolved":False}
            state["edges"].append(entry)
            # Every original failure has its source-bound record; the new
            # relation may be transport or implication, not raw function equality.
            for i,a in enumerate(builder(edge)):
                thm,src=source(edge,a,i)
                module="SecondPass_"+edge["id"]+"_"+str(i)
                path=work/(module+".lean")
                path.write_text(src)
                obj=objects/(module+".olean")
                rec=prior.execute([*flags(),"--root="+str(work),"-o",obj,path],env,
                                  out/(module+"-compile.log"),timeout=240)
                item={"strategy":a["strategy"],"relation":a["relation"],"parameters":a["parameters"],
                      "module":module,"theorem":"FormalTargetSecondPass."+thm,
                      "sourceSha256":prior.digest(path),"compile":rec,"independentlyReplayed":False,
                      "scopedCandidateChecked":False, "closesEdge":a.get("closesEdge", True)}
                entry["attempts"].append(item)
                text=(out/rec["log"]).read_text(errors="replace")
                reports=[line for line in text.splitlines() if line.startswith("'FormalTargetSecondPass."+thm+"'")]
                allowed=False
                if len(reports)==1:
                    m=re.search(r"depends on axioms: \[(.*)\]$",reports[0])
                    allowed=reports[0].endswith("does not depend on any axioms") or bool(m and set(m.group(1).split(", "))<=ALLOWED)
                item["axiomReports"]=reports
                if rec["exitCode"]==0 and obj.is_file() and allowed and "sorryAx" not in text:
                    before={str(f):prior.digest(f) for f in obj.parent.glob(obj.name+"*") if f.is_file()}
                    rr=prior.execute([*flags(),replay],dict(env,ERH_BATCH_MODULE=module,ERH_BATCH_OLEAN=str(obj)),
                                     out/(module+"-replay.log"),timeout=240)
                    item["replay"]=rr
                    mark=(out/rr["log"]).read_text(errors="replace").splitlines().count("KERNEL_REPLAY "+module)==1
                    after={str(f):prior.digest(f) for f in obj.parent.glob(obj.name+"*") if f.is_file()}
                    item["independentlyReplayed"]=rr["exitCode"]==0 and mark and before==after
                    item["objectFamilySha256"]=before
                    if item["independentlyReplayed"]:
                        accepted_modules.append(module)
                if not item["independentlyReplayed"]:
                    quarantine=out/"quarantine"
                    quarantine.mkdir(exist_ok=True)
                    for f in obj.parent.glob(obj.name+"*"):
                        shutil.move(str(f),str(quarantine/f.name))
                save(out/"packet.json",state)
        state["candidateModuleCount"]=len(accepted_modules)
        # Dense audit includes every owned declaration of every new replayed
        # candidate, including private unused helpers. Do not promote a
        # partially checked candidate or a mere type mismatch diagnostic.
        state["denseAuditPassed"]=False
        if accepted_modules:
            ac=prior.execute([*flags(),"--root="+str(auditor.parent),"-o",out/"FullRebuildAudit.olean",auditor],
                             env,out/"auditor-build.log",timeout=240)
            state["auditorCompile"]=ac
            if ac["exitCode"]==0:
                mods=sorted(accepted_modules)
                rootfile=out/"root-modules.txt"
                rootfile.write_text("\n".join(mods)+"\n")
                report=out/"declaration-audit.json"
                call=out/"AuditSecondPass.lean"
                call.write_text("\n".join("import "+m for m in mods)+"\nimport FullRebuildAudit\n#full_rebuild_audit "+json.dumps(str(report))+"\n")
                ar=prior.execute([*flags(),call],dict(env,ERH_ROOT_MODULES_FILE=str(rootfile)),
                                 out/"declaration-audit.log",timeout=600)
                state["auditExecution"]=ar
                if report.is_file():
                    a=json.loads(report.read_text())
                    state["denseAuditPassed"]=ar["exitCode"]==0 and a["accepted"] is True and a["rootModules"]==mods and a["allTransitivePrivateBodiesLoaded"] is True and set(a["actualAxioms"])<=ALLOWED and a["additionalAxioms"]==[]
        for entry in state["edges"]:
            for item in entry["attempts"]:
                item["scopedCandidateChecked"]=item["independentlyReplayed"] and state["denseAuditPassed"]
            entry["checkedRelations"]=[i["relation"] for i in entry["attempts"] if i["scopedCandidateChecked"] and i["closesEdge"]]
            entry["checkedSupportingRelations"]=[i["relation"] for i in entry["attempts"] if i["scopedCandidateChecked"] and not i["closesEdge"]]
            # A verified transport or implication is evidence for the edge,
            # not proof of the originally ill-typed raw equality.
            entry["disposition"]="checked_transport_or_relation" if entry["checkedRelations"] else "unresolved_second_pass"
        prior.verify_family(inputs,family)
        state["allPriorObjectsUnchanged"]=True
        state["allPlannedEdgesAttempted"]=[x["edgeId"] for x in state["edges"]]==state["plannedEdges"]
        state["checkedEdgeCount"]=sum(bool(x["checkedRelations"]) for x in state["edges"])
        state["unresolvedEdgeCount"]=len(selected)-state["checkedEdgeCount"]
        state["packetComplete"]=state["allPlannedEdgesAttempted"]
        print("SECOND_PASS_PACKET",args.packet,"checked",state["checkedEdgeCount"],"unresolved",state["unresolvedEdgeCount"],flush=True)
        need(state["packetComplete"],"Incomplete queue packet")
        if accepted_modules:
            need(state["denseAuditPassed"],"Candidate dense audit failed")
    except BaseException:
        (out/"failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        save(out/"packet.json",state)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--artifact",type=Path,required=True)
    p.add_argument("--metadata",type=Path,required=True)
    p.add_argument("--replay-metadata",type=Path,required=True)
    p.add_argument("--packet",type=int,choices=range(PACKETS),required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--frontier",type=Path)
    p.add_argument("--frontier-sha256")
    run(p.parse_args())
