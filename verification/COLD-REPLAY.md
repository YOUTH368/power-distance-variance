# Clean project replay evidence

All 321 listed Lean project modules, including the 89 separately identified historical dependencies, were compiled in dependency order in a single newly created clean project object directory with Lean 4.33.1, asynchronous elaboration disabled, one compilation worker, and warnings treated as errors. Pinned external libraries (Mathlib and its sibling packages) were already built; this is not a claim of rebuilding Mathlib from scratch.

The replay was staged in an unchanged clean object directory as four consecutive source-prefix extensions: 271 modules / 921 checks, 309 / 997, 316 / 1008, and final 321 / 1016. Each extension verified the exact earlier source files and recorded logs before appending the next source modules. Each stage exited 0. No pre-existing author/neutral project object was imported.

The final per-module table `cold-replay-receipts.tsv` records SHA256 of actual source, cold object and cold raw log. Every cold object (321/321) matches its separately recorded independent or historical compatible-replay object, and every raw log (321/321) matches the corresponding exact recorded reference. All 1016 named axiom checks report only standard Lean axioms, or no axioms. These are verification checkpoints, not distinct original results.

This evidence is a reproducibility record (not a statement of external peer review). The provided `replay.sh` independently rebuilds the full list in a freshly created object directory with external dependency pins validated and exact raw log checking.
