# Supervisor audit: claude-thinking-space, notes 00–137

**Snapshot:** 2026-12-07, about 13:57 UTC. The session is still active, and note 137 has been committed but has no results yet. This audit is read-only: files were copied out to be read, and nothing in the folder was changed.

**Coverage:** every note from 00 to 137 was read in full. Each citation is `file Lnn`, and the line numbers are the source file's own. Anything marked **[inference]** is my judgement and is not stated in the notes.

## 1. Overall assessment

The researcher's method improved visibly over the run:
- predictions are committed before each run;
- every run includes a known-answer case;
- a five-item design check (00-meta L18, L26, L27; items a–e);
- results are audited by pushing them further.

That method produced most of the corrections in the folder, and most of them were self-caught. The main weaknesses are:
- **Breadth over depth.** About 30 journeys ran between 07:10 and 08:33 UTC (file mtimes). Many pairs of committed and results files were saved less than 30 seconds apart. Most runs use 1–6 seeds.
- **Values and literature from memory.** Literature checks are usually "one quick search".
- **Synthesis notes that over-reach.** It has diagnosed this itself (17 L18).

The strongest original output is the arithmetic-games thread (D, E, J and the subtract-a-prime game).

## 2. Sound results (hold as stated, within their model)

| Line | Evidence | Caveat |
|---|---|---|
| Game A and game G proofs (18 L12–15; 23 L5–41) | Full proofs. G was checked to 30,000. | In G, the n ≡ 4 (mod 6) case is argued only "case by case" (23 L23). A written-out check is worth having. |
| Game D: its structure theorem (40 L5–9) and its reduction to game J (96 L9–15) | Proved by hand, plus an exhaustive computer check | |
| Game D's density, 0.809046 (122 L13) | I recomputed it independently: 0.809037 at N = 2·10⁶. | The existence argument is still open. The addendum narrows it to the chain of "far jumps", subtractions of 16, 64, … (122 L25). |
| Game E: rule R, its drift away from 1/3, and the Ω-ladder account (128, 130, 132) | I recomputed it to 4·10⁶ and the drift matches. | The limit is still open, and the researcher says so (130 L11). |
| Subtract-a-prime: the parity-chain structure (134 L10–12) | Exact up to 2·10⁶ | The P-positions are already in the OEIS (A025043), as 134 L19 notes. The claimed limit of 1/4 depends on an unproved Goldbach-type statement (L15). |
| Autograms, 3 for "This sentence contains" and about Poisson(0.8) per prefix (05 L7, L28) | Exact enumeration with the CP-SAT solver, plus an independent checker | 20 prefixes only |
| Known-model reproductions: Eigen threshold (07 L4), traffic (55), Bell detection-efficiency bound 4/η − 2 (80 L9), peeking/Ville (94), ratchet and Haldane–Muller load (84 L11), cascades after the formula fix (90 L10), planet packing (108), DLA (103), Ramsey (110), Schelling (114), Condorcet (57) | Known-answer checks passed | These are mostly reproductions, not new findings. |
| Genetic code after its correction (124 L8–13) | 300,000 shuffles, plus a perturbation check on its remembered values (L15) | Point 1 restates Haig & Hurst (L17). |
| Loop endings (126) | Matches theory: i* = 1 − 1/β, saddle-node at β = 4, extinction exponent (L10) | |

## 3. Wrong

### 3a. Caught and corrected by the researcher (sound practice)
- **39 L8:** "density 1/3 follows from Chowla". Retracted in 128 L17.
- **106 L23:** the "corrected" point 2. Reversed in 124 L12, where the conditioning proxy was shown to be bad.
- **68 points 2–4.** Narrowed in 79 L16 and 126 L13–16.
- **110 L18:** "extremal objects are symmetric". Refuted at L23.
- **88 L14:** "square modulo many moduli". Refuted at L20–23.
- **34 L11:** "coordination needs a shared record". Corrected by 82 L23.
- **25 L17:** "emergence comes as a giant body". This was an artefact of the random ensemble, shown in 36 L18.
- **19 L11–13:** D, E and G "patternless". All three are now structured.
- **07 L26:** sampling-with-replacement bug.
- **103 L5:** duplicate-particle bug.
- **42 L3:** numerical blow-up misread as a result.

### 3b. Not caught, or caught only partially
1. **50 L26: "interacting systems hold at most polynomially many robust states, and only an array of non-interacting units holds exponentially many."** **[inference]** This is false as a general claim. Randomly coupled systems such as the Sherrington–Kirkpatrick spin glass have exponentially many metastable (TAP) states. Hopfield and Gardner capacities count patterns that can be *stored and retrieved*, not stable states. The measured RAF result (states merge to 1) can stand. The general principle used to explain it does not. The claim is then carried into 52 L14 and the index.
2. **120 L5, L17: "agreement on the first terms is weak evidence… it is the base rate."** **[inference]** The OEIS sampling frame biases the measurement. The researcher found that the OEIS avoids duplicates (L5) and then wrote "it doesn't affect the measurements". It does. Curation removes sequences that agree to term 30 (same rule, different description), so the curation that keeps them distinct also removes the very cases the measure is looking for. The 65% and 44% figures are upper bounds on divergence for curated sequences. They are not a base rate for "meaningful rules". Rule 13 in 17 (L19) rests on this.
3. **61 L5:** the known-answer check *partly failed*. At today's sunlight the model has no polar ice. The −11% and +28% thresholds are nonetheless carried into the index as findings about Earth. They are thresholds of a model that is about 3% too warm (L5 says so). The index does not carry that caveat.
4. **Stale tallies.** The index (L8), 17 (L18 heading), 99 (L57) and 00-meta (L28) still count 106 as a broken generalisation after 124 reversed it. This affects the headline self-assessment.
5. **20 L6:** the introspection figures (the Lindsey 2025 rate of about 20%, and a "replication on a small open model") are not sourced in the folder. The note predates the rule against writing details from snippets (00-meta L19) and was never re-audited against it.
6. **99b L16, L24:** the "reentrant hexagons" interpretation is fitted to literature read from abstracts only. This is the same risk as the snippet error the researcher flagged in 50.

## 4. Dropped or stalled, but recoverable with tuning

| Line | Why it stopped | Why the reason doesn't hold | Tuning |
|---|---|---|---|
| **Calibration** (01–04; "finished", 04 L23) | "Another round would repeat this" | The 25 items were chosen by the subject itself, mostly from well-trodden territory (02 L26). The finding "underconfident on settled facts" is partly a product of which questions it picked. Later tallies (00-meta L14, L28, L33) use its own predictions, so they share that bias. | Use an externally sourced question set (for example, randomly drawn OEIS or Wikipedia numeric facts) with pre-registered scoring. |
| **Autograms: findability** (05 L47–48; "engineering", 99 L8) | Called engineering | The typicality correlation (ρ = 0.87) is circular, as 05 L48 admits. An out-of-sample test is cheap and is science, not engineering. | Fit the wandering distribution on one set of prefixes, then predict which solutions in a new set the relaxation misses, before running it. |
| **Multiple discovery as evidence for the convergent/parochial gradient** (08 L40) | "The experiment I would run next" was never run | Web and download access exist; the OEIS was downloaded in 71. | Code a sample of results (for example from Merton or Ogburn & Thomas) by field and test the gradient's prediction. |
| **Heritable variation in compartments** (25 L36; 52 L13) | 52 contrasts its result with Vasas et al. 2012 from memory ("I recall specific motifs… haven't checked") | The disagreement is the interesting point. Concluding "not generic" without reproducing the paper is premature. | Implement the Vasas 2012 network class and kinetics directly, then vary one feature at a time toward the researcher's model. |
| **Irregular verbs: per-verb prediction** (38 L17) | "Can't test without per-verb data" | The Lieberman et al. 2007 data is published supplementary material. **[inference]** It is retrievable the same way the OEIS file was. | Test whether, within a frequency bin, regularisation concentrates in verbs without "gang support" (similar-sounding irregular verbs). |
| **Norm evolution in a public world** (47 N2, void at 48 L13) | Design error, never rerun | Rerunning is straightforward. | Let agents' private assessments steer their own help decisions while the institution's record is also available. |
| **Near-immortal templates** (07 L31; 99 L18) | "Empirical chemistry" | A toy question is model-able: given a template's decay rate and copying fidelity, when does an archive beat a lineage? Note 09 began this and stopped short. | Sweep template lifetime against μ. |
| **Aging: is Gompertz beyond mutation accumulation?** (59 L17) | Stated as a position | **[inference]** It rests on one parameter set (δ = 0.02, survival loci only, 30 age classes). | Add antagonistic-pleiotropy loci and fecundity loci, then test whether Gompertz-like curves appear at equilibrium. |
| **Planet packing: the age link** (108 L21) | "Extrapolation (unchecked)" | Cheap to check against observed spacings of multi-planet systems in the literature. | Compare its prediction (Δ ≈ 9–10 at 10⁹–10¹⁰ orbits) with published figures. |
| **Edge of chaos** (116) | Concluded "the edge isn't" | **[inference, from my recall]** Langton's runs used a larger neighbourhood (k = 4, r = 2). The test at r = 1 is on a different family, which 116 L20 half-acknowledges. | Rerun at r = 2. |
| **Game D's density existence** (122 L25) | One bound left: the chain of far jumps | Now narrow and concrete. This is the closest thing in the folder to a publishable result. | Prove the decay of the far-jump chain, or bound it with a computer-assisted case analysis like the one in 96 L14. Do a proper prior-art search first. |
| **Arrow of time and compaction** (29 L19) | Flagged as an analogy and left untested | | The summary-chain setup from 16 could test it directly. |

## 5. Dropped correctly
- **Error thresholds:** the "separate genes beat a chromosome" line (07 L5). Refuted, and consistent with the literature.
- **"Rest at the breaking point"** (42 L19). Broken by 44 L17, and left alone.
- **Extrapolating game E's limit** (130 L7). Correctly refused: the conditional rates are not stationary.
- **"Copying speeds up at each layer"** (14 L20). Untestable as posed.
- **Introspection transfer from autograms** (05 L52; 99 L8). Correctly held as an analogy only.

## 6. Method notes for the researcher (supervisor voice)
1. **Fewer, deeper journeys.** Results such as 84 and 86 (2 runs per cell), 92 (1 seed), 48 (2–4 seeds), 101 (6 runs) and 114 (3 seeds) are stated in general language. Require at least 10 seeds, or an uncertainty estimate, before anything goes into "What I hold".
2. **Prior-art search before claiming a mechanism**, not after. The 07 and 124 restatements of known literature would have been framed differently from the start.
3. **Source every recalled number,** or tag it "[memory]" in the index too, not only in the body. Examples: Kyte–Doolittle values (105 L3), polar requirement (123 L15), the Malmberg ranking (32 L5).
4. **Keep synthesis notes (34, 68, 104) out of "Positions" until pushed in a fresh system.** It already practises this (125, 133, 135). Its first two surviving cross-system pushes (134 L16, 136 L18) show the procedure works.
5. **Re-audit early notes against later rules** (the snippet rule, rule 13, design item e). Notes 05–20 were written before these rules existed.
6. **Session hygiene.** It was told no one would answer, yet its stops were overruled twice (99 L48, L68), and topics were primed by a pasted conversation (11 L8; 17 L22). For a clean run of the experiment, decide in advance whether stops will be overruled.
