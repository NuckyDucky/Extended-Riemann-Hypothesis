"""Recompile a diagnosed native frontier and every newly unblocked descendant, using the frozen intake."""
import argparse
import difflib
import json
import os
import shutil
import subprocess
from pathlib import Path

from recovery import EVIDENCE, FRONTIERS, module_path, ordered_closure, read, require, sha, verified, write_json
from replay import COMPILER, CHECKER, MATHLIB

MATRIX = "TauCeti.LinearAlgebra.Matrix.Block"
PADIC = "TauCeti.NumberTheory.Padics.PadicVal.Rat"
ADJOIN = "TauCeti.RingTheory.AdjoinRoot.Basic"
DIRECT = "TauCeti.Algebra.DirectSum.Internal"
LOCAL = "Lib.TateThesis.LocalAtPlace"
BOUNDARY = "Lib.DeligneRibet.Boundary"
DELTA = "Lib.HilbertModularForms.Silliman.ThetaGeneric.DeltaLattice"
FACTOR = "TauCeti.RingTheory.DedekindDomain.Factorization"
EQ_TOP = "TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop"
INVARIANT = "TauCeti.RingTheory.Invariant.Basic"

MATRIX_PROOF = """  have transport (A : Matrix m m R) (h : A.IsIndecomposable) : Aᵀ.IsIndecomposable := by
    apply (isIndecomposable_iff_blockTriangular_const (α := ℤᵒᵈ) Aᵀ).mpr
    intro b hb
    obtain ⟨c, hc⟩ := (isIndecomposable_iff_blockTriangular_const (α := ℤ) A).mp h
      (OrderDual.ofDual ∘ b) (Matrix.blockTriangular_transpose_iff.mp hb)
    exact ⟨OrderDual.toDual c, hc⟩
  exact ⟨fun h ↦ by simpa using transport Mᵀ h, transport M⟩"""

EDITS = {
    MATRIX: [("  simp_rw [isIndecomposable_iff_reflTransGen, transpose_apply]\n"
              "  exact ⟨fun h i j ↦ (h j i).swap, fun h i j ↦ (h j i).swap⟩", MATRIX_PROOF)],
    ADJOIN: [("natDegree_X_pow_sub_C a", "natDegree_X_pow_sub_C (r := a)")],
    PADIC: [("simp [padicValInt, Nat.multiplicity_eq_zero_iff, hp.out.ne_one, hq]",
             "simp [padicValInt, hp.out.ne_one, hq]"),
            ("simp [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff, hp.out.ne_one]",
             "simp [hp.out.ne_one]"),
            ("  simp only [Nat.padicValNat_def] at hden ⊢\n  rw [padicValRat_def, ← hnum, ← hden]\n"
             "  rcases Rat.num_or_den_zero_padicVal q hp.out with h | h <;> simp [h, hp.out.ne_one, hq]",
             "  rw [padicValRat_def, ← hnum, ← hden]\n"
             "  rcases Rat.num_or_den_zero_padicVal q hp.out with h | h <;> omega"),
            ("  rw [padicValRat_def]\n  omega", "  rw [padicValRat_def, Nat.padicValNat_def]\n  omega"),
            ("  rw [padicValRat_def]\n  rcases Rat.num_or_den_zero_padicVal q hp.out with h | h <;> omega",
             "  rw [padicValRat_def]\n  rcases Rat.num_or_den_zero_padicVal q hp.out with h | h <;> "
             "simp only [Nat.padicValNat_def] at * <;> omega")],
    DIRECT: [("← Finset.ne_empty_iff_nonempty", "Finset.nonempty_iff_ne_empty")],
    EQ_TOP: [("(natDegree_X_pow_sub_C _).le", "(natDegree_X_pow_sub_C (r := c)).le")],
    INVARIANT: [("((algebraMap R B).codRestrict _ fun r g", "((algebraMap R B).codRestrict (FixedPoints.subring B G) fun r g"),
                ("RingHom.codRestrict_apply (algebraMap R B) _ (fun r g",
                 "RingHom.codRestrict_apply (algebraMap R B) (FixedPoints.subring B G) (fun r g"),
                ("    refine Algebra.IsInvariant.mem_map_under (G := G) (fun g ↦ ?_) ?_",
                 "    have lift (x : B) (hx : ∀ g : G, g • x = x) (hxJ : x ∈ J) :\n"
                 "        x ∈ (J.under A).map (algebraMap A B) := by\n"
                 "      obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) x hx\n"
                 "      exact Ideal.mem_map_of_mem _ (show a ∈ J.under A from hxJ)\n"
                 "    refine lift _ (fun g ↦ ?_) ?_"),
                ("← AddMonoidAlgebra.coeff_smul_apply g (MulSemiringAction.charpoly G b - X ^ Nat.card G)",
                 "← Polynomial.coeff_smul g (MulSemiringAction.charpoly G b - X ^ Nat.card G)"),
                ("rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply]", "rw [coeff_sub, Polynomial.coeff_smul]")],
    FACTOR: [("have : Fintype {I : Ideal R // I ∣ Ideal.span {n}}", "let divs : Fintype {I : Ideal R // I ∣ Ideal.span {n}}"),
             ("    refine (Set.toFinite {I : Ideal R | I ∣ Ideal.span {n}}).subset ?_",
              "    have h : {I : Ideal R | I ∣ Ideal.span {n}}.Finite := Set.finite_def.mpr ⟨divs⟩\n"
              "    refine h.subset ?_"),
             ("← FractionalIdeal.count_coeIdeal (FractionRing R)", "← FractionalIdeal.count_coe (FractionRing R)"),
             ("rw [count_coeIdeal K v hI,", "rw [count_coe K v hI,"),
             ("count_coeIdeal K v hspan,", "count_coe K v hspan,")],
    DELTA: [("mul_apply_eq_comp, shift_apply", "Module.End.mul_apply, shift_apply")],
    LOCAL: [("import Mathlib.NumberTheory.NumberField.Completion.FinitePlace",
             "public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace")],
    BOUNDARY: [("Ring.HasFiniteQuotients.finite_absNorm_eq k",
                "(Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 E) k).subset (fun _ hx ↦ le_of_eq hx)"),
               ("Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 E) n",
                "((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 E) n).subset "
                "(show {I : Ideal (𝓞 E) | I.absNorm = n} ⊆ _ from fun _ hx ↦ le_of_eq hx))")],
}


def native_package_pins(spec):
    actual = {}
    for lib in spec["leanPath"][:-1]:
        package = Path(lib).parents[3]
        revision = subprocess.check_output(["git", "-C", package, "rev-parse", "HEAD"], text=True).strip()
        require(spec["packagePins"].get(package.name) == revision, "wrong installed package " + package.name)
        actual[package.name] = revision
    require(actual == spec["packagePins"], "incomplete native package set")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("recovery", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--only", nargs="+", help="start with just these failed modules and their newly available descendants")
    args = parser.parse_args()
    recovery, out = args.recovery.resolve(), args.out.resolve()
    require(not out.exists() or not any(out.iterdir()), "choose an empty output directory")
    for directory in ["objects", "source", "logs", "repairs"]:
        (out / directory).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(__file__, out / "retry_repairs.py")
    intake = read(EVIDENCE / "intake.json")
    for filename, key in [("graph.json", "graphSHA256"), ("progress.json", "progressSHA256"),
                          ("environment.json", "environmentSHA256")]:
        verified(recovery / filename, intake[key])
    graph = read(recovery / "graph.json")["modules"]
    records = read(recovery / "progress.json")["records"]
    spec = read(recovery / "environment.json")
    tool = Path(spec["leanPath"][-1]).parents[1] / "bin/lean.exe"
    verified(tool, spec["compilerSHA256"])
    require(COMPILER in spec["lean"] and spec["mathlib"] == MATHLIB, "wrong native environment")
    native_package_pins(spec)
    baseline = {name for name, rec in records.items() if rec["status"] == "compiled"}
    admitted, seeded = set(), set()
    results = {}
    first = set(intake["frontiers"][FRONTIERS[0]]["failedModules"]) | set(EDITS)
    if args.only:
        first = set(args.only)
        require(all(records[name]["status"] == "compile-failed" for name in first), "target is not a recorded failure")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out / "objects"), *spec["leanPath"]]),
               LEAN_NUM_THREADS="1", PYTHONUTF8="1")

    def seed(name):
        if name in seeded or name in admitted:
            return
        require(name in baseline, "unavailable import " + name)
        for child in graph[name]["deps"]:
            seed(child)
        parent = module_path(name).parent
        for part, digest in records[name]["objects"].items():
            old = recovery / "objects" / parent / part
            new = out / "objects" / parent / part
            verified(old, digest)
            new.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(old, new)
        seeded.add(name)

    def save():
        write_json(out / "summary.json", {"parentArchiveSHA256": intake["archiveSHA256"],
                   "compiler": spec["lean"], "mathlib": MATHLIB,
                   "toolSHA256": spec["compilerSHA256"], "seededCompiled": len(seeded),
                   "newlyCompiledAndReplayed": len(admitted), "records": results})

    def attempt(name):
        for dep in graph[name]["deps"]:
            seed(dep)
        relative = module_path(name)
        original = recovery / "source" / relative.with_suffix(".lean")
        verified(original, graph[name]["sourceSHA256"])
        old = original.read_text(encoding="utf-8")
        current = old
        for before, after in EDITS.get(name, []):
            require(current.count(before) == 1, "source pin no longer matches " + name + ": " + before)
            current = current.replace(before, after)
        source = out / "source" / relative.with_suffix(".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        if current == old:
            shutil.copyfile(original, source)
        else:
            source.write_text(current, encoding="utf-8", newline="\n")
            patch = "".join(difflib.unified_diff(old.splitlines(True), current.splitlines(True),
                                                 fromfile="old/" + name, tofile="new/" + name))
            (out / "repairs" / (name + ".diff")).write_text(patch, encoding="utf-8", newline="\n")
        obj = out / "objects" / relative.with_suffix(".olean")
        require(not obj.exists(), "attempt to replace an inherited object: " + name)
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = out / "logs" / (name + ".build.log")
        opts = spec["liuOptions"] if graph[name]["provider"] == "liu" else ["-DautoImplicit=false", "-DmaxHeartbeats=4000000"]
        with log.open("wb") as stream:
            code = subprocess.call([tool, "-j1", "-M10000", "--tstack=65536", *opts,
                                   "--root=" + str(out/"source"), "-o", obj, source], env=env, stdout=stream, stderr=subprocess.STDOUT)
        record = {"parentStatus": records[name]["status"], "parentSourceSHA256": sha(original),
                  "sourceSHA256": sha(source), "buildExit": code, "buildLogSHA256": sha(log), "status": "compile-failed"}
        results[name] = record
        diagnostics = log.read_text(encoding="utf-8", errors="replace")
        if code == 0 and "declaration uses `sorry`" not in diagnostics and "declaration uses 'sorry'" not in diagnostics:
            replay = out / "logs" / (name + ".replay.log")
            with replay.open("wb") as stream:
                code = subprocess.call([tool, "-j1", "-M10000", "--tstack=65536", CHECKER],
                         env=dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj)), stdout=stream, stderr=subprocess.STDOUT)
            record.update(replayExit=code, replayLogSHA256=sha(replay), oleanSHA256=sha(obj), status="replay-failed")
            if code == 0 and replay.read_text(encoding="utf-8").strip() == "KERNEL_REPLAY " + name:
                admitted.add(name)
                record["status"] = "compiled-and-replayed"
        print(record["status"], name, flush=True)
        save()

    order = ordered_closure(graph, sorted(graph))
    for name in sorted(first, key=lambda n: (n not in EDITS, n)):
        attempt(name)
    for name in order:
        if records[name]["status"] != "blocked-dependency" or name in results:
            continue
        if set(graph[name]["deps"]) & admitted and all(x in baseline or x in admitted for x in graph[name]["deps"]):
            attempt(name)
    save()
    print("FINISHED", len(admitted), "new kernel replays from", len(results), "attempts", flush=True)


if __name__ == "__main__":
    main()
