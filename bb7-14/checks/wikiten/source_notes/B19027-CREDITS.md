# Credits and provenance

Jeff Ketchersid found G12 and directed this search. OpenAI Codex (GPT-6) found the ten-state table during this project and developed the 140-fold calculation and proof. The name B19027 comes from the local search index.

## Mathematical construction

The development extends the [G12 counter](https://github.com/jeff8765/busy-beaver/tree/290a87580c5e7bc0272a373d0cb50da92a568e8d/BB7/verify_g12), the [U166 proof](https://github.com/jeff8765/busy-beaver/tree/290a87580c5e7bc0272a373d0cb50da92a568e8d/BB8/verify_u166) and the [W208-I proof](https://github.com/jeff8765/busy-beaver/tree/290a87580c5e7bc0272a373d0cb50da92a568e8d/BB9/verify_w208). The directories G12, GCert, Seven, BB10, Four, Five, Return, Repair, Round and Cross contain shared or adapted code from that work. The source digests in [sources.sha256](../sources.sha256) identify the exact files used here, including the generated ones.

The return construction draws on [maxilism's analysis of the 1RB machine](https://github.com/maxilism/busy-beaver-research/tree/b7bb428532b01a91bcb054c0b6bf03d83a3b157b/support/verification/bb-x-2/g12-return), © 2026 maxilism, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). In particular it uses pulse descent, 5-adic linearization, separation by epoch, affine renewal and the change of reference at the exceptional return. See the [U166 credits](https://github.com/jeff8765/busy-beaver/blob/290a87580c5e7bc0272a373d0cb50da92a568e8d/BB8/verify_u166/CREDITS.md) for the earlier adaptations.

This proof also draws on the local five-round proofs for g97875, g101474 and c3832. The [U18 proof](https://github.com/jeff8765/busy-beaver/tree/main/BB10/verify_u18) supplies the shared counter calculation, opening, 140-fold return and final steps. The revisions for B19027 change the transition on I1, check its effect on the tape and the two new bridges, and join seven exceptional returns to prove an eightfold bound. Adapted material is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Attribution does not imply endorsement.

## Software

The BusyCoq sources are from [BusyCoq](https://github.com/meithecatte/busycoq/tree/bd2e36f6aa204eb011742d2ca6c8741102b2e59e), © 2023 Maja Kądziołka. The [BusyCoq license](../BusyCoq/LICENSE) and [LibTactics license](../BusyCoq/LICENSE-LibTactics) are included. These files retain their original licenses.
