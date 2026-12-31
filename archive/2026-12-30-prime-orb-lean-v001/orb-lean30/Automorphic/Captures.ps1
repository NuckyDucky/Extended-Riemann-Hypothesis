# Record compiler captures separately from any engine publication.
$ErrorActionPreference='Stop'
$D=$PSScriptRoot
$store=(Resolve-Path "$D/../../lean-research-engine/.data/projects/checked").Path
$proofs=foreach($name in 'Cauchy','Mixing','Probes','Family'){
  $pin="$D/Accepted$name.txt"
  if(!(Test-Path $pin)){continue}
  $log=(Get-Content $pin -First 1)
  if((Get-Content "$D/$log" -Tail 1) -ne 'ExitCode=0'){throw "$log failed"}
  $file=Get-Item "$D/$name.lean"
  $key=[Convert]::ToHexString([Security.Cryptography.SHA256]::HashData([Text.Encoding]::UTF8.GetBytes($file.FullName.ToLowerInvariant()))).ToLowerInvariant()
  $sha=(Get-FileHash $file).Hash.ToLowerInvariant()
  $capture="$store/$key/$sha"
  $receipt=Get-Content "$capture/receipt.json" -Raw|ConvertFrom-Json
  if($receipt.module -ne $name -or $receipt.sha256 -ne $sha -or $receipt.source -ne $file.FullName -or $receipt.libraries.Count -ne 0){throw $name}
  foreach($part in $receipt.parts.PSObject.Properties){
    $path=(Resolve-Path "$capture/$($part.Name)").Path
    if((Get-FileHash $path).Hash -ne $part.Value){throw $path}
    [pscustomobject]@{module=$name;source_sha=$sha;exit_log=$log;log_sha=(Get-FileHash "$D/$log").Hash.ToLowerInvariant();receipt_sha=(Get-FileHash "$capture/receipt.json").Hash.ToLowerInvariant();object_sha=$part.Value;objectPath=$path}
  }
}
$proofs|Export-Csv "$D/Captures.tsv" -Delimiter "`t" -UseQuotes AsNeeded

