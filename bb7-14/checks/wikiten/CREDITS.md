# Sources and credits

Jeff Ketchersid found G12 and directed this search. OpenAI Codex (GPT-6) found the two ten-state tables during this project and developed the calculations and proofs. B19027 and U18 are search identifiers.

* [B19027 credit and sources](source_notes/B19027-CREDITS.md)
* [U18 credit and sources](source_notes/U-CREDITS.md)

The upper bound for U18 adapts this project's width and configuration arguments for W208-I, the nine-state pair and c3832. It checks the U18 opening, all six rounds and the terminal path for this specific machine. The final comparison uses the literal runs and a checked equality of the two copies of the growth hierarchy.

In the joint development, U18-specific module names and directories begin with U. The two proof guides retain their original short names and link to the corresponding sources here. Both developments use identical copies of BB10, BusyCoq, G12 and GCert. Those 42 modules are included once. The [source manifest](sources.sha256) covers the files as used in this package.

BusyCoq and LibTactics retain their original licenses, distributed in [BusyCoq/LICENSE](BusyCoq/LICENSE) and [BusyCoq/LICENSE-LibTactics](BusyCoq/LICENSE-LibTactics). The individual credits give upstream revisions and notices for adapted material.
