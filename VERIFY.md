# Check ERH from a fresh clone

## Lean 4.37 research sources

Use [the research branch](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/4.37.0-revision) for the project and the prime-cylinder proofs. An extracted `ERH-4.37.zip` works with the same two commands. They require Python 3.11 or newer and run offline.

```sh
python3 -I -B verification/combined-437/build.py --project --plan
python3 -I -B verification/liu-cylinder/independence/verify.py --plan
```

Use [the joint replay](verification/combined-437/README.md#all-research-groups-together) to check the proof terms with Lean 4.37.0 and the pinned Mathlib. The [historical finite-grid source port](verification/finite-grid-437/source/README.md) has its own 4.37 check and includes the tensor proof. The [cylinder review](verification/liu-cylinder/independence/README.md) lists the exact hypotheses of the independent work.

## Archived Lean 4.35 proof export

The `verify.py` launcher below checks the historical kernel export with Lean 4.35.0. The Lean 4.37 research check above has no dependency on that toolchain.

The quickest route uses Python 3.10+ with its standard `lzma` module and the official Lean kernel. It needs no Wolfram license, GitHub account, Mathlib installation or project build. Run these commands in a terminal. Use `python3` if your system calls Python 3 by that name.

```sh
git clone --depth 1 --filter=blob:none --sparse https://github.com/NuckyDucky/Extended-Riemann-Hypothesis.git erh
cd erh
git sparse-checkout set erh_verify standalone wolfram/Verification
python verify.py
```

A full checkout also works. Allow several GiB of temporary space and tens of minutes for replay. Use a short Windows path such as `C:\erh`. The launcher unpacks 19 compressed proof parts, verifies the full and statement digests, checks the target and three axioms, and calls Lean's stock `leanchecker --from-export` in a fresh directory. Wait for **both** final lines and exit code zero.

```text
Lean default kernel accepts the solution
STANDALONE_ERH_PASS FieldTarget.FiniteGrid.supplied_erh
```

The elapsed clock measures time. Lean does not supply an intermediate percentage. The initial evidence audit concerns saved Wolfram records. Only the final lines above confirm fresh Lean kernel acceptance.

## Choose a checker

| Goal | From the checkout | After installing the Python package |
|---|---|---|
| Replay the full proof with Lean | `python verify.py` | `erh-lean` |
| Force a fresh private toolchain | `python verify.py lean --download` | `erh-lean --download` |
| Validate the two recorded Wolfram runs only | `python verify.py audit` | `erh-verify audit` |
| Rebuild an importable proof module and test LeanLink | `python verify.py rebuild --download --bridge --out proof-project` | `erh-verify rebuild --download --bridge --out proof-project` |
| Run Wolfram with the pinned paclets installed | `python verify.py wolfram` | `erh-wolfram` |
| Build the paclets from source and run Wolfram | `python verify.py wolfram --source` | `erh-wolfram --source` |

To install the commands, run `python -m pip install .` from the repository root in a virtual environment. For a portable wheel, run `python -m pip wheel --no-deps . --wheel-dir dist`. Install the resulting file with `python -m pip install path/to/file.whl`. The wheel includes the proof, its source companion with attribution, the scripts and public records. Both commands share the same data. The package has no third-party Python runtime dependencies. Use `python -m erh_verify` if the scripts directory is outside your PATH. There is no need to install a package from a public package index.

### Toolchain and trust

Review the scripts before executing code from a checkout. The launcher selects Lean 4.35.0 with Elan or uses `LEAN435_BIN`. If Lean is absent or you request `--download`, it downloads the [official ZIP](https://github.com/leanprover/lean4/releases/tag/v4.35.0) (about 900 MB), verifies the [pinned SHA-256](erh_verify/toolchain.py) and expands it under a new temporary directory. This private copy is removed on exit. ZIPs are pinned for x64 Windows, Linux and macOS, and arm64 Linux and macOS. Hosted tests cover x64 Linux and Windows. If another Lean version is on PATH, retry with `--download`. For offline use with a preinstalled toolchain, follow the [standalone guide](standalone/README.md).

[Rebuild.lean](standalone/Rebuild.lean) starts with an empty kernel environment, replays the published terms, checks quotient constants, verifies the root and its type, and writes the checked constants into one new `FiniteGridERH.olean` with zero project imports. The launcher then runs `leanchecker --fresh` on that module. The optional [bridge check](standalone/Bridge.lean) builds the upstream LeanLink Lean library and asks it to import the module, walk the theorem's dependencies and check the count, final name, batch 34 boundary and inclusion of `label_slack`. Look for `ERH_MODULE_RECHECK_PASS` and `LEANLINK_CONE_PASS`.

This reconstructs the proof dependencies from kernel terms. Re-elaborating the historical tactic scripts and rebuilding all historical supplier libraries is a separate [source build](standalone/README.md#historical-tactic-build). The [statement and its meaning](standalone/README.md#compare-the-target-independently) can be inspected separately.

## Optional native Wolfram check

Use your own activated [Windows Wolfram Engine 15.0.0](https://www.wolfram.com/engine/), with `wolframscript` on PATH, and a supported C compiler for TypeTheory. Keep ample RAM, paging space and free disk. The original runs used a 32 GiB PC. The supervisor preserves 3 GiB of RAM and 8 GiB of free disk. A resource stop or missing license leaves the result incomplete.

* With **Wolfram/LeanLink 1.2.15** and **WolframInstitute/TypeTheory 0.92.1** installed, use `erh-wolfram`. LeanLink looks under the Elan toolchain directory. Use `--download` to create a temporary one. The command compiles a new checker unless you pass `--library` pointing to a trusted build.
* With **`--source`**, the launcher downloads a private Lean toolchain and pinned [LeanLink](https://github.com/WolframInstitute/LeanLink/tree/fc0d5c0a61eb35010a9c18e0f78cb729cee03f9d) and [TypeTheory](https://github.com/WolframInstitute/TypeTheory/tree/05a520e4aafa0c5b94c6bd9452c355ac41b3072f) source archives, verifies their digests, builds LeanLink and its native shim, loads the source paclets and compiles the checker. Also install CMake, Ninja and x64 MinGW GCC. Set `ERH_WOLFRAM_ROOT` for a nondefault Engine path.
* The new module has different binary hashes from the original multi-module project. The [original checker](wolfram/Verification/closure/Release.wls) still enforces the archived type and term, the full dependency order signature, compiled program hash, controls, root, axiom list and zero holes. The [launcher](wolfram/Verification/closure/replay.py) checks the receipt and all 34 batches. Use a new `--out` directory or look for `erh-result-*`. Only `PASS  Fresh Wolfram full` and a fresh `TYPE_THEORY_ACCEPTED` receipt establish success.

The [two earlier native results](wolfram/Verification/closure/README.md) used the original compiled project. They do not establish native acceptance of the new single-module route. A complete licensed run of this new route remains unconfirmed.

## GitHub Actions

[Clean ERH replay](.github/workflows/clean-replay.yml) uses stock hosted machines. Linux installs the Python package and replays the theorem outside the checkout. Windows rebuilds the proof module and checks the LeanLink dependency walk. Neither job starts Wolfram. The [companion workflow](.github/workflows/wolfram.yml) separately checks the historical receipts and finite tests.

[Optional licensed Wolfram replay](.github/workflows/wolfram-licensed.yml) runs only by manual dispatch on `main` with the authorization box selected. It uses a fresh Windows runner and can spend **Wolfram Service Credits**. Ordinary cloning, installation, pushes, pull requests and Lean runs never dispatch that job.

1. In your own fork, review the workflow and scripts. Create the GitHub environment `wolfram`. Restrict deployment to the protected `main` branch and use reviewer approval where available.
2. If you decide to pay for a run, follow [Wolfram's GitHub Actions guide](https://resources.wolframcloud.com/PacletRepository/resources/Wolfram/PacletCICD/tutorial/GitHubActionsQuickStart.html) and [license duration settings](https://reference.wolfram.com/language/ref/CreateLicenseEntitlement.html). Allow enough time for compilation and the full check. Store your own time-limited entitlement ID in the environment secret `WOLFRAMSCRIPT_ENTITLEMENTID`. Never commit the value, paste it into chat or use an account password in its place.
3. In **Actions → Optional licensed Wolfram replay → Run workflow**, select `main` and explicitly authorize one run. Review the job log and the new result artifact. A skipped job has checked nothing. Standard [runner resources](https://docs.github.com/en/actions/reference/runners/github-hosted-runners) may be insufficient for the native stage.

Use `python -B tests/test_replay.py` and `python -I -B wolfram/Verification/closure/test_closure.py` for the local launcher tests. These perform no paid work.
