param(
    [Parameter(Mandatory)][int]$Rank,
    [Parameter(Mandatory)][string]$OutputPath
)
$ErrorActionPreference = 'Stop'
$worker = Join-Path $PSScriptRoot 'a243071_two_block_bigint.ps1'
$completed = @{}
if (Test-Path -LiteralPath $OutputPath) {
    foreach ($line in Get-Content -LiteralPath $OutputPath) {
        if ($line -match '^shard=(\d+) rank=(\d+) \d+: p=\d+, extra=\d+, prefixes=\d+, tested=\d+, fixed=\[[0-9, ]*\]$') {
            if ([int]$Matches[2] -ne $Rank) { throw 'Output contains a different rank.' }
            if ($completed.ContainsKey([int]$Matches[1])) { throw 'Duplicate shard row.' }
            $completed[[int]$Matches[1]] = $true
        } else { throw 'Unrecognized output row; inspect before resuming.' }
    }
}
$shards = @(0) + @(($Rank)..3)
foreach ($shard in $shards) {
    if ($completed.ContainsKey($shard)) { continue }
    $result = & pwsh -NoProfile -File $worker -MinRank $Rank -MaxRank $Rank -RootShard $shard
    if ($LASTEXITCODE -ne 0 -or @($result).Count -ne 1) { throw "Shard $shard failed." }
    $line = "shard=$shard rank=$Rank $result"
    Add-Content -LiteralPath $OutputPath -Encoding utf8 -Value $line
    Write-Output $line
}

