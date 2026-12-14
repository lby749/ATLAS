$ErrorActionPreference = 'Stop'
$inventory = @{
    'fig1_atlas_overview_en.pdf' = 'd069a8decc4039bde0ae2ef6150255ea211fc64444e4293c7f4ea8c3380cbde5'
    'fig1_atlas_overview_en.png' = '428570a450662ee82b1006cba1256d33c49f4aef5e543c18732517ca5ef0f24f'
    'fig1_atlas_overview_en.svg' = '80a2da62f069956b3b30e6c97e902f817053decb201af4978f3ef63469f051cf'
    'fig1_atlas_overview_zh.pdf' = '62a2fcd06f47460ff7d46a59f2a800d2f7dc6e9aa7a22a32ee91c2d1ec861dc8'
    'fig1_atlas_overview_zh.png' = 'fdf8a8c3b4be4f107a2a34636bfe2163f6b4b8b969d48f7fe9fc9be662916456'
    'fig1_atlas_overview_zh.svg' = 'bfcfa1dca67528066cf425132a4a543783344a287202d3880272a62ca18a8d43'
    'fig2_atlas_singularity_en.pdf' = '6230dba0b1fe4d294efecba6e3536fdc95ce1b5212514275a8e6a84be13199c4'
    'fig2_atlas_singularity_en.png' = '7cdb4eccd21618070610d2036a71c930e2966ec982f719ec8db82b3d6cf26ca6'
    'fig2_atlas_singularity_en.svg' = '19b2291af19bec6d46ed703c356f264bd9518c6c5f4e8870f237d2b5e1b4d06f'
    'fig2_atlas_singularity_zh.pdf' = '5d0b24fd563c054240a477765330d16e5fe8e832378399d2be68aa9eee6586ac'
    'fig2_atlas_singularity_zh.png' = '71dfd7da4f80cdc220870b80194df596820d846aefbc9a2384d5e0dc8d8c2074'
    'fig2_atlas_singularity_zh.svg' = '316120fd57eb11f88a7480624be40ba2c0b3a1d454e9195f429d2287515e3743'
    'fig6_atlas_architecture_en.pdf' = '2c17206332097160222d1c5a32ba4da89ec7bb08c8f1e4f6eb0af1209dcad24c'
    'fig6_atlas_architecture_en.png' = '7d34187898b45fdc2f591f9ad800f8fe21fb79d6b586843f5a840e48b7e077e2'
    'fig6_atlas_architecture_en.svg' = '14db99c97e4135245f4e1beb5e755e1d40f3febb641ed07b761b14ffc43586da'
    'fig6_atlas_architecture_zh.pdf' = 'a7e32e9a69681c51e3776e1c5294f105d8cdb704ec49e6acf3111341f30d24cc'
    'fig6_atlas_architecture_zh.png' = 'ecbf64720ae4c7f122a32588ee59d4849c048cfb2e36724437d569eadbd20015'
    'fig6_atlas_architecture_zh.svg' = 'a3dbe423e97c2484782ac88d5dd3ddc478a791281f2f6383bfb4c0f76d9f2aad'
    'MANIFEST.md' = '1dfd4335dfc19bd4b8c1e525324959c9e2a9306cd3d5174724a8a76612c9d69e'
}
foreach ($name in $inventory.Keys) {
    $file = Join-Path $PSScriptRoot $name
    if ((Get-FileHash -LiteralPath $file -Algorithm SHA256).Hash -ne $inventory[$name]) { throw "Changed file preserved. Review $name" }
}
$archive = Join-Path $PSScriptRoot ('archive-atlas-' + (Get-Date -Format yyyyMMdd-HHmmss-fff))
New-Item -ItemType Directory -Path $archive | Out-Null
foreach ($name in $inventory.Keys) { Move-Item -LiteralPath (Join-Path $PSScriptRoot $name) -Destination $archive }
Write-Output $archive
