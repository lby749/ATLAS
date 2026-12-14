$ErrorActionPreference = "Stop"
$Here = Split-Path -Parent $MyInvocation.MyCommand.Path
python (Join-Path $Here "verify_all_lean4.py") @args
if ($LASTEXITCODE -ne 0) {
  exit $LASTEXITCODE
}
