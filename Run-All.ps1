<#
.SYNOPSIS
    One-click verification entry point for the ATLAS 8-Paper Release & Reproducibility Package.
.EXAMPLE
    .\Run-All.ps1 -Mode all
    .\Run-All.ps1 -Mode cpu
    .\Run-All.ps1 -Mode lean
#>
param(
    [ValidateSet("all", "cpu", "lean", "eng", "papers", "audit")]
    [string]$Mode = "all",
    [switch]$RebuildPapers,
    [switch]$CleanLakeCache
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $MyInvocation.MyCommand.Path
$ArgsList = @((Join-Path $Root "run_all.py"), "--mode", $Mode)
if ($RebuildPapers) { $ArgsList += "--rebuild-papers" }
if ($CleanLakeCache) { $ArgsList += "--clean-lake-cache" }

Write-Host "[ATLAS Release] Running verification mode: $Mode"
& python @ArgsList
exit $LASTEXITCODE
