# Replaying the analytic calibration tests

From the ERH-Local project root in PowerShell, run the following commands. The saved run used Python 3.12 and the local python-flint 0.8.0 in work/orb-integrated30/oldpy. Both scripts locate that directory relative to themselves. Keep Python assertions enabled. Each command writes only to this test directory.

```powershell
$python = "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
$dir = 'work/ellipse-research31/review-session/growing/radial-test'
& $python -B "$dir/Radial.py" 640 > "$dir/Run640.json"
if ($LASTEXITCODE -ne 0) { throw '640-digit run failed' }
& $python -B "$dir/Radial.py" 760 > "$dir/Run760.json"
if ($LASTEXITCODE -ne 0) { throw '760-digit run failed' }
& $python -B "$dir/Check.py" > "$dir/Checked.json"
if ($LASTEXITCODE -ne 0) { throw 'Cross-check failed' }
Get-Content "$dir/Checked.json" -TotalCount 10
```

To check the saved results without recomputing the fits, run the first two assignments and then `& $python -B "$dir/Check.py"`. [Checked.json](Checked.json) records six matching fitted poles, 24 matching complex estimates and 24 matching absolute-error enclosures. Agreement means that the corresponding balls overlap. It does not imply identical intermediate rounding.

[Radial.py](Radial.py) uses the [stored Mellin input balls](../data/All.json) and verifies their hash and the recorded source hash. It assumes their [quadrature error analysis](../data/Report.md). Each test applies a linear multiplier and adds the coefficients of exp(q). The fixture for the deliberate cancellation brackets the first quartet by the level equation. Its ball encloses the exact multiplier that removes the first pole. The fitter receives only the resulting coefficients. Both leading nodes are decoded and labeled before selecting index one. The [reference for scoring](../../quadrature/Errors.json) is read after all fits.

The fit uses every coefficient through height 153, 203 or 320, degree six, and radius one. The inverse-defect test and six disjoint Rouché disks justify the polynomial fit and its roots as described in [the causal review](../review/CausalReview.md). The two scalar inversions use the real interval [1.25,12] in these tests. The [calibration review](../CalibrationReview.md) derives the monotonicity and explains the limits of the claim. These are constructed finite calibrations. This script does not establish accuracy for arbitrary gain functions at finite heights.
