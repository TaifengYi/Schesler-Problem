# Checking the paper against Lean

The main results are Theorem 1 and Corollary 2 in [Schesler.pdf](Schesler.pdf). The mapping from statements to declarations is in Appendix A. [Paper.lean](../Paper.lean) imports the complete proof and checks the displayed formulas in the notation of the paper.

## Sources

The original proof files match [the proof revision](https://github.com/TaifengYi/Schesler-Problem/commit/6ac2d40dec1d834e78f31739e796e1b7de92b970). The only addition in [the companion revision](https://github.com/TaifengYi/Schesler-Problem/commit/e549a7e03e0c89a6f774463d9bb910343e2def32) is Paper.lean. The complete archive also contains this paper directory. Repository access is unnecessary when using the archive.

## Core and companion

Run the following from the directory containing lakefile.toml. The pinned versions are Lean 4.37.1 and Mathlib v4.37.1. For a clean machine, install elan and allow Lake to retrieve the pinned dependencies and the Mathlib cache. Both checksum manifests use paths relative to the project root.

```sh
sha256sum --check SHA256SUMS
sha256sum --check paper/SHA256SUMS
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean GeometryAudit.lean
lake env lean Replay.lean
lake env lean Paper.lean
```

The original audits list 104 and 47 declarations. The [companion audit](CompanionAudit.txt) lists nine. Each line should report exactly `propext`, `Classical.choice` and `Quot.sound`. The original replay checks the closure of Geometry, which contains 99 local modules and 4,067 distinct declaration names.

## Including the companion in the replay

The supplementary replay changes only the first import in [Replay.lean](../Replay.lean) from Geometry to Paper. The following commands compile the companion to Lake's library directory, then run the replay from the project root.

```sh
lake env lean -o .lake/build/lib/lean/Paper.olean Paper.lean
lake env lean paper/ReplayPaper.lean
```

The [recorded result](CompanionReplay.txt) covers 100 local modules and 4,083 distinct declaration names. The replay rejects local axioms, proof holes and imports of the statement file in the proof closure. The kernel environment is initialised with the external dependencies.

## Independent statement comparison

With Python 3, leanexport and con-ron on the executable search path, run

```sh
lake build Challenge
lake env python3 verify_extended.py
```

The 104 placeholder warnings in Challenge belong to the statement side. The verified comparison checks these targets plus ten additional targets, including the seven geometric inputs and the unconditional rank-two existence theorem. It excludes the later companion. See [the original verification record](../VERIFICATION.md) for exact scope, versions and logs. The recorded local runs used the pinned dependency checkouts and cached libraries. A new network fetch was not tested.

## Typesetting

Run pdfLaTeX twice on Schesler.tex in the paper directory. The figures use TikZ and require no external images. The manuscript uses the AMS article class (amsart) with Latin Modern, amssymb, needspace, microtype, array, booktabs, TikZ, hyperref and bookmark. Both diagrams use black and white. The first distinguishes newly excluded rays from earlier exclusions by filled and open circles.
