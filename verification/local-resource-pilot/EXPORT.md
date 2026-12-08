# Portable dependency export

The local and Colab resource experiments reuse the source-built foundation from
run **47726225013, attempt 1**, produced by control commit
`f32927e264e4940077d84cfdc23ae96e457d32c5`. They do not rebuild that foundation or
claim to belong to its hosted campaign.

The original artifact **16026049284** is 2,738,954,134 bytes. Its SHA-256 is
`ee87a06361cfc38c4652ae4e4f22cec3cc082ebe2aa876eb6d89a3bc895187e6`.
The connected artifact downloader has a 512 MiB per-artifact limit, so the bounded
`Export pinned foundation for local pilots` workflow authenticates the original
artifact metadata and complete ZIP, then splits that same ZIP into eleven parts
of at most 256 MiB. It performs no Lean compilation and issues no proof result.

The exporter uses only `contents: read` and `actions: read`. Its temporary GitHub
token is read from the environment and is removed on cross-origin redirects.
No token or temporary signed download URL is written to the manifest or repo.
Checkout and artifact upload actions are pinned by commit.

## Reconstructing the provider

Download the `local-pilot-foundation-metadata-<export-run>-<attempt>` artifact and
the eleven `local-pilot-foundation-part-00` through `part-10` artifacts with the
same suffix. GitHub wraps each part in an artifact ZIP. Validate those wrappers
against their authenticated API digests, then extract the single named part.

`export-manifest.json` records the expected part names, offsets, sizes, and
SHA-256 hashes. Verify every part and concatenate them in its exact index order.
Require the resulting ZIP to match both the original byte count and original
SHA-256 above before extracting any compiler input. The original artifact
identity remains the provider identity; the exporter run is transport provenance.

`foundation-zip-index.json` records uncompressed member sizes so clients can check
the selected dependency footprint before unpacking. Its hash is bound by the
export manifest. Reject insufficient free space; do not blindly extract the whole
foundation. The local pilot must verify each selected object's hash against the
original authenticated foundation inventory and use fresh project output paths.

The local pilot records its own actual machine resources, source/compiler pins,
commands, logs and results. It never changes the full-campaign acceptance gates.
