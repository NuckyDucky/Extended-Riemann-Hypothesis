# Seventh-pass Dottie reinforcement candidate

Source-pinned derivative of sixth-pass runner at 26957df2f3d7a653796f7c3744fa79d93c22d05a. The existing
sixth-pass archive is authenticated, with all nine source/object families,
four independent replay receipts and dense audit preserved. New roots are
DottieLowHeightReinforcement, DottieHeight100Reinforcement and
DottieCertificateReinforcement. Missing/affected source owners are selected
by the existing graph planner; the old graph must be unchanged.

Retains original Hu/count authentication, independent replay and dense audit.
The expanded audit checks actual low-height, height-100, Hu and Dirichlet
proof paths. --plan-only authenticates and plans without issuing acceptance;
--upload publishes a 7z and checksum on successful verification. The original
checkout and previous runner are unchanged. This candidate is not executed yet.
No all-height sextic coverage or explicit coefficient tables are claimed.
