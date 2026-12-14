$ErrorActionPreference = 'Stop'
$root = (Resolve-Path -LiteralPath (Split-Path -Parent $PSScriptRoot)).Path
$report = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'checks.json') -Raw -Encoding UTF8 | ConvertFrom-Json
$files = @(
  foreach ($entry in $report.checks.PSObject.Properties) {
    if ($entry.Name -notmatch '^fig(1_s1_rmsnorm_dit|1_s3_cot_physics|6_s4_forging_seq)_(en|zh)$') { throw 'Unexpected figure key' }
    foreach ($ext in 'svg','pdf','png') {
      $p = Join-Path $root ($entry.Name + '.' + $ext)
      if ((Get-FileHash -LiteralPath $p -Algorithm SHA256).Hash -ne $entry.Value.sha256.$ext) { throw "Modified file, stopped before archiving $p" }
      $p
    }
  }
)
if ($files.Count -ne 18) { throw 'Expected 18 verified files' }
$dest = Join-Path $root ('archive_' + (Get-Date -Format 'yyyyMMdd_HHmmss_fff'))
New-Item -Path $dest -ItemType Directory | Out-Null
foreach ($file in $files) { Move-Item -LiteralPath $file -Destination $dest }
Write-Output $dest
