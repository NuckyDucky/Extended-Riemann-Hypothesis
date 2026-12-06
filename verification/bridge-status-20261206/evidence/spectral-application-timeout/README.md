# Spectral application timeout evidence

This directory preserves compact evidence from [run 47627313172, application job 146011749004](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47627313172/job/146011749004).

The job's command was limited to **170 minutes**. It ran from approximately 08:20:32 to 11:10:32 UTC on December 6, 2026, then exited with **124** and the recorded bounded-execution `TimeoutError`. It completed **510 of 838 selected source modules**; the remaining 328 and all application acceptance stages were pending. Its last completed module was `Lib.GaloisRep.BaseChange.BaseChangeLevel`. The timeout interrupted `Lib.GaloisRep.BaseChange.BaseChangeEigenchar`.

`manifest.json`, `failure.txt`, and the last completed module's resource log are exact original archive members. `completed-records-and-plan-excerpt.json` is explicitly labelled: it contains derived counts and selected JSON entries from the original full records and plan. `job-log-excerpt.txt` contains identified, unchanged line ranges from the separately retrieved job log, separated by added excerpt headings. The interrupted module's original compiler/resource logs are empty; their hashes and empty text are recorded in the JSON excerpt.

`provenance.json` identifies the original diagnostic artifact, its GitHub digest, every preserved file's digest, and the source members/line ranges used for excerpts. This small package does not contain the 510 individual compiler logs, full source plan, or proof object archive. It grants no new theorem acceptance and does not alter the separate successful core result.

The [application-only continuation](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645913062) was queued at commit `c5bbff4f44405150c8f041d274a9f7a1b1caa79f`. Its actual application positive-control verdict is pending; it must perform all original acceptance checks after restoring authenticated completed compilation.
