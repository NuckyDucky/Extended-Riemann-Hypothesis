# Axiom candidate replay passed; native interface remains unresolved

The [independent replay job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753/job/146065724119) completed successfully in 1470.55 seconds, approximately 24 minutes 30 seconds. It exited zero without a timeout and emitted exactly one marker:

```text
KERNEL_REPLAY AxiomDedekindTransportedCandidate
```

This is a fresh independent replay of the exact authenticated candidate object, SHA256 `5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d`. The original authenticated checkpoint records 113,343 selected and saved declarations. That count comes from the original checkpoint; the fresh replay log identifies the module but does not print a declaration count.

The separate [interface job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753/job/146065724049) had already completed both native-statement comparisons with a mismatch. The [summary job](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644316753/job/146073122706) therefore remains red: it requires both the independent replay and the exact interface checks. Its failure does not indicate a second replay failure.

The combined receipt records `independentCandidateReplayPassed: true`, `exactInterfacesAndAxiomsPassed: false`, and `continuationGatesPassed: false`. Both root axiom reports in the adjacent interface evidence contain only the standard three axioms; the false combined interface-and-axiom flag is caused by the exact statement mismatches. `accepted` and `providerIssued` remain false. No native provider, upstream Main acceptance, or new mathematical statement follows from this replay alone.

Both new artifact ZIPs were authenticated against GitHub metadata, byte counts and SHA256 digests. The summary's hashes match the exact retained replay and interface results, and its logical result was recomputed with the unchanged continuation driver. See [provenance.json](provenance.json) for the retained-file hashes and exact artifact identities.
