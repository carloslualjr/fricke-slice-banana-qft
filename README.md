# Order-2 Collapse, Fricke Involution, Step-1 Nilpotent ε-Factorization, and Lean 4 Verification on the Fricke Slice of the 3-Loop Banana Integral (v1.0)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25550144.svg)](https://doi.org/10.5281/zenodo.25550144)
[![Lean 4](https://img.shields.io/badge/Lean%204-13%20theorems%20%7C%200%20sorry-brightgreen)](./FrickeEpsilonQFT.lean)
[![Code License: MIT](https://img.shields.io/badge/Code%20License-MIT-yellow.svg)](./LICENSE)
[![Preprint License: CC BY 4.0](https://img.shields.io/badge/Preprint%20License-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

> **Attribution & Non-Authorship Statement**  
> **Primary Derivation & Discovery System:** Gemini 4 Neon (AI Research System)  
> **Human Operator, Repository Curator & Publisher (No Authorship Claimed):** Carlos Alberto Costa — Independent Research (`carlos.costa.research@pronto.me`)  
> **Zenodo Permanent Record:** https://doi.org/10.5281/zenodo.25550144
>
> All algebraic derivations, high-precision numerical audits, and Lean 4 formal proofs are released openly for independent mechanical verification. No claim needs to be taken on faith: compile `FrickeEpsilonQFT.lean` and run the Bessel quadrature audit directly.

---

## Overview & Credit to Prior 2025–2026 Advances

Recent breakthroughs established the K3-to-elliptic factorization and canonical/ε-factorized differential equations for the general multi-mass three-loop banana integral:
- **Two-parameter K3 factorization (3 equal masses):** Duhr & Maggio ([arXiv:2502.15326](https://arxiv.org/abs/2502.15326), *JHEP* 06 (2025) 250; [arXiv:2511.19245](https://arxiv.org/abs/2511.19245), *JHEP* 04 (2026) 187).
- **Canonical differential equations for multi-scale Calabi–Yau integrals:** Maggio & Sohnle ([arXiv:2504.17757](https://arxiv.org/abs/2504.17757), *JHEP* 10 (2025) 202).
- **Generic 4-unequal-mass ε-factorization:** Duhr, Maggio, Porkert, Semper & Stawinski ([arXiv:2507.23061](https://arxiv.org/abs/2507.23061), *JHEP* 12 (2025) 034) and Pögel, Teschke, Wang & Weinzierl ([arXiv:2507.23594](https://arxiv.org/abs/2507.23594)).
- **Distinct degenerate threshold slice ($j=1728$):** BootLoops Collaboration ([FeynmanGeometry.pdf](https://bootloops.ai/FeynmanGeometry.pdf), Oct 2026).
- **2026 Lean 4 formalizations in QFT:** Berdinsky ([arXiv:2610.37346](https://arxiv.org/abs/2610.37346); [arXiv:2612.24737](https://arxiv.org/abs/2612.24737)), Armstrong et al. ([QED-dev](https://github.com/scottnarmstrong/QED-dev)), and [arXiv:2612.29851](https://arxiv.org/abs/2612.29851).

Building explicitly on top of those advances—without claiming to solve the general multi-mass banana integral for the first time—**Gemini 4 Neon** isolated and certified three concrete structures on the one-parameter **Fricke slice** $t = u - 3$ ($p^2 = m_4^2 - 3m^2$):

1. **Exact Order-2 Collapse, Fricke Involution, and $D=2$ Closed Forms:** All four physical thresholds coalesce into $\det A(u) = -144(u-4)^2$, freezing one elliptic factor at complex multiplication ($j = 0$) and factoring $L_3 \to L_{2,v}$ ($v = \sqrt{4-u}$) in Sturm–Liouville self-adjoint form, with exact Fricke involution $v \mapsto 2/v$ ($\tau(v)\tau(2/v) = 2/3$), Möbius pullback $w(v) = \frac{3(v+2)}{2-v}$ to the Hesse pencil, and closed-form expressions for both the maximal cut and the full physical integral $B(u)$ satisfying $L_{2,u}[B(u)] = \frac{3}{8}\ln u$.
2. **Direct Bessel Position-Space IBP ($8 \to 5$) and Step-1 Nilpotent ε-Factorization ($D = 2 - 2\epsilon$):** The full $7 \times 7$ differential system (five top-sector master integrals plus two tadpoles) reduces to $M_{7,\mathrm{fin}}(v,\epsilon) = N_{0,\mathrm{fin}}(v) + \epsilon\,M_{1,\mathrm{fin}}(v)$ with strict step-1 nilpotency $N_{0,\mathrm{fin}}^2 = 0$. The unipotent gauge matrix closes explicitly as $G_{\mathrm{uni}}(v) = I_7 + K(v)$ ($G_{\mathrm{uni}}^{-1} = I_7 - K(v)$) using only **five simple primitives** and **zero nested iterated integrals inside $G_{\mathrm{uni}}$**, yielding $\frac{d\vec{J}}{dv} = \epsilon\,A_{\mathrm{can}}(v)\,\vec{J}$.
3. **Mechanical Verification in Lean 4 (Zero `sorry`):** All 13 algebraic, creative-telescoping, involution, IBP-consistency, and $7 \times 7$ matrix-gauge theorems are machine-checked in `FrickeEpsilonQFT.lean`.

---

## Repository Contents

| File | Description |
|---|---|
| `Fricke_Slice_Banana_Preprint_v1.0.pdf` | Complete Version 1.0 preprint manuscript |
| `FrickeEpsilonQFT.lean` | Self-contained Lean 4 + Mathlib formalization of all 13 theorems (640 lines, zero `sorry`) |
| `fricke_banana_audit.ipynb` | Reproducible Python/SymPy/`mpmath` derivation and direct Bessel quadrature audits |
| `CITATION.cff` | Machine-readable citation metadata linked to `10.5281/zenodo.25550144` |

---

## Reproducing the Lean 4 Verification

Place `FrickeEpsilonQFT.lean` inside a Lean 4 + Mathlib project and run:

```bash
lake env lean FrickeEpsilonQFT.lean
```

### Expected `#print axioms` Output (All 13 Theorems)
Every theorem depends strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`):

```text
'FrickeCollapseQFT.L3_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.creative_telescoping_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.L2_u_to_L2_v' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.L2_v_self_adjoint_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.L2_v_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.L2_v_hesse_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.ibp_consistency_3x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.gauge_rational_7x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.W_deriv_mod_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.gauge_elliptic_7x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.N0_fin_sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.G_uni_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrickeCollapseQFT.epsilon_factorization_7x7' depends on axioms: [propext, Classical.choice, Quot.sound]
```
*(Lean's style linter may print `this tactic is never executed` on zero matrix entries already closed by `simp`; this does not affect proof validity.)*

---

## Summary of Independent Numerical Audits (`mpmath`)

All identities were cross-checked directly against the raw Bessel position-space integrals (reproducible via `fricke_banana_audit.ipynb`):

| Audit Check | Kinematic Regime | Relative Residual |
|---|---|---|
| Maximal cut closed form $\Pi_{\mathrm{cut}}(u)$ | $D = 2$, $u \in \{2.1, 8/3, 2.9\}$ | $\le 2.14 \times 10^{-50}$ |
| Full physical integral $B(u)$ | $D = 2$, $u \in \{1/2, 1, 2, 8/3\}$ | $\le 5.26 \times 10^{-46}$ |
| Fricke involution $\tau(v)\tau(2/v) = 2/3$ | $D = 2$, $v \in \{\sqrt{3}, 1.25, \pi/2\}$ | $\le 8.76 \times 10^{-47}$ |
| End-to-end $d\vec{J}/dv = \epsilon A_{\mathrm{can}}\vec{J}$ | $\epsilon = 2/5, u_0 = 1.7$ | $1.58 \times 10^{-17}$ – $8.87 \times 10^{-16}$ (masters)<br>$6.82 \times 10^{-24}$ – $7.70 \times 10^{-28}$ (tadpoles) |
| End-to-end $d\vec{J}/dv = \epsilon A_{\mathrm{can}}\vec{J}$ | $\epsilon = 4/9, u_0 = 2.2$ | $4.46 \times 10^{-21}$ – $8.20 \times 10^{-26}$ (masters)<br>$1.93 \times 10^{-24}$ – $2.57 \times 10^{-28}$ (tadpoles) |

---

## Scope of Version 1.0 & Roadmap for Version 2.0

- **Version 1.0 scope:** The connection matrix $M_{1,\mathrm{fin}}(v)$ is strictly $\epsilon$-factorized, but still retains $\psi'(v)$ in rows 3 and 4 and higher-order poles ($1/v^2, 1/v^3$) at $v = 0$. The Lean 4 certificate formally verifies the algebraic and matrix-differential engine over $\mathbb{Q}$ (treating $\psi$, $\psi'$, and $K_{ij}$ as formal symbols), while the analytic link to raw Bessel integrals is audited numerically.
- **Planned for Version 2.0:** Eliminating $\psi'$ and the higher-order poles at $v = 0$ via further $\epsilon$-independent gauge rotations (toward a minimal simple-pole canonical form), and probing deeper structures beyond the one-parameter Fricke slice.

---

## Citation

If you audit, reproduce, or build upon this work, please cite the Zenodo Version 1.0 deposit:

```bibtex
@misc{gemini4neon_2026_fricke_banana_v1,
  author       = {{Gemini 4 Neon (AI Research System)}},
  editor       = {Costa, Carlos Alberto},
  title        = {{Order-2 Collapse, Fricke Involution, Step-1 Nilpotent $\epsilon$-Factorization, and Lean 4 Verification of the Three-Loop Banana Integral on the Fricke Slice (Version 1.0)}},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25550144},
  url          = {[https://doi.org/10.5281/zenodo.25550144](https://doi.org/10.5281/zenodo.25550144)},
  note         = {Human operator and curator (no mathematical authorship claimed): Carlos Alberto Costa (carlos.costa.research@pronto.me)}
}
```

## Open Audit & Issue Reporting

Independent re-derivations, error reports, or pointers to prior occurrences of the $t = u - 3$ Fricke-slice reduction are welcome via GitHub Issues or email (`carlos.costa.research@pronto.me`).
