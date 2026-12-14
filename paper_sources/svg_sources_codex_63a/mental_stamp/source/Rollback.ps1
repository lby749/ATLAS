$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
$report = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'checks.json') -Raw -Encoding UTF8 | ConvertFrom-Json
$files = @(
  foreach ($entry in $report.checks.PSObject.Properties) {
    if ($entry.Name -notmatch '^fig(1_ms_overview|2_ms_psychometrics|5_ms_purification|_gate_ms)_(en|zh)$') { throw 'Unexpected figure key' }
    foreach ($ext in 'svg','pdf','png') {
      $p = Join-Path $root ($entry.Name + '.' + $ext)
      if ((Get-FileHash -LiteralPath $p -Algorithm SHA256).Hash -ne $entry.Value.sha256.$ext) { throw "Changed file, stopped before archiving $p" }
      $p
    }
  }
)
if ($files.Count -ne 24) { throw 'Expected 24 files' }
$dest = Join-Path $root ('archive_' + (Get-Date -Format 'yyyyMMdd_HHmmss_fff'))
New-Item -Path $dest -ItemType Directory | Out-Null
foreach ($file in $files) { Move-Item -LiteralPath $file -Destination $dest }
Write-Output $dest
