# Recalculate in a new folder. Never changes a shared check, index, or saved run.
param([string]$Destination,[string]$Python)
$ErrorActionPreference='Stop'
if (!$Python) { $Python=Join-Path $HOME '.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe' }
if (!$Destination) { $Destination=Join-Path $PSScriptRoot ('rerun-'+[guid]::NewGuid().ToString('N').Substring(0,10)) }
if (Test-Path -LiteralPath $Destination) { throw 'Choose a new result directory.' }
$dest=(New-Item -ItemType Directory -Path $Destination).FullName
$original=$env:SPIN31_RUN
$pp=$env:PYTHONPATH
try {
    $env:SPIN31_RUN=$dest
    $packages=Join-Path (Split-Path $PSScriptRoot) 'orb-integrated30/review/maintest/Lib/site-packages'
    if (Test-Path $packages){ $env:PYTHONPATH=$packages }
    & $Python -B -c "import flint; assert flint.__version__ == '0.9.0'"
    if ($LASTEXITCODE){ throw 'The pinned python-flint package is required.' }
    function Invoke-SpinRecord([string]$File,[string]$Name,[int[]]$Options=@()){
        $start=[System.Diagnostics.Stopwatch]::StartNew()
        & $Python -B (Join-Path $PSScriptRoot $File) @Options | Set-Content -LiteralPath (Join-Path $dest $Name) -Encoding utf8
        if ($LASTEXITCODE){ throw "Failure while computing $Name" }
        Write-Output ("{0} {1:N3}s" -f $Name,$start.Elapsed.TotalSeconds)
    }
    Invoke-SpinRecord 'hankel/Check.py' 'Exact.json'
    Invoke-SpinRecord 'alternate/Check.py' 'Alternate.log'
    Invoke-SpinRecord 'Axes.py' 'Axes.json'
    Invoke-SpinRecord 'direct/Direct.py' 'Baseline.json' @(235,168,100,5,0)
    foreach($row in @(@(100,285,194,325,220),@(200,405,327,450,353),@(400,735,610,775,640),@(600,1025,881,1060,913),@(800,1320,1160,1380,1200))){
        $n=$row[0]
        Invoke-SpinRecord 'direct/Direct.py' "Integral$n.json" @($row[1],$row[2],$n,5,1)
        Invoke-SpinRecord 'direct/Direct.py' "Repeat$n.json" @($row[3],$row[4],$n,5,2)
    }
    foreach($step in @('Measured','Compare','Paint','Alias')){
        $out=if ($step -eq 'Compare') {'Comparison'} else {$step}
        Invoke-SpinRecord "direct/$step.py" "$out.json"
    }
    & $Python -B (Join-Path $PSScriptRoot 'Verify.py') $dest
    if ($LASTEXITCODE){ throw 'Verification failed.' }
    Write-Output "Verified results in $dest"
} finally {
    $env:SPIN31_RUN=$original
    $env:PYTHONPATH=$pp
}
