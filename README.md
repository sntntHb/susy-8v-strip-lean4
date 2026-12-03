# Exact Inhomogeneous Eigenvalue of the Open Supersymmetric Eight-Vertex Strip Transfer Matrix (`ORB-PHYS-67`)

[![Verify Lean 4](https://github.com/sntntHb/susy-8v-strip-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/susy-8v-strip-lean4/actions/workflows/verify.yml)

[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24759056.svg)](https://doi.org/10.5281/zenodo.24759056)
[![Version DOI (v1.0.0)](https://zenodo.org/badge/DOI/10.5281/zenodo.24759057.svg)](https://doi.org/10.5281/zenodo.24759057)
[![Unsolved Science PR #3861](https://img.shields.io/badge/Unsolved%20Science-PR%20%233861%20(3%2F3%20CI%20PASS)-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/3861)

> **Archived Release (`v1.0.0`)**:
> - **Concept DOI (All Versions)**: [`10.5281/zenodo.24759056`](https://doi.org/10.5281/zenodo.24759056)
> - **Version DOI (`v1.0.0`)**: [`10.5281/zenodo.24759057`](https://doi.org/10.5281/zenodo.24759057)
> - **Unsolved Science PR**: [`Okidoki9903/unsolved-science#3861`](https://github.com/Okidoki9903/unsolved-science/pull/3861) (OPEN, 3/3 CI PASS)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-67** inside OpenProblemBench (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)) — proving **Conjecture 5.1** of Hagendorf and Liénardy ([`arXiv:1911.03348`](https://arxiv.org/abs/1911.03348)) for **all strip lengths** $`L \ge 1`$, **arbitrary inhomogeneities** $`u_1, \dots, u_L \in \mathbb{C}`$, and **generic elliptic nome** $`0 < p < 1`$ at $`\eta = \pi/3`$, $`t = \pi/6`$.

---

## Proof Summary & Main Results

1. **Pole-Free CYSW Normalization & Holomorphicity:**
   Rescaling $`R_{\mathrm{cysw}}(u) = R(u)/a(0)`$, $`K^-_{\mathrm{cysw}}(u) = \frac{\vartheta_1(2u,p)}{2\vartheta_1(u,p)}K_\theta(u)`$, and $`K^+_{\mathrm{cysw}}(u) = K^-_{\mathrm{cysw}}(u + 2\eta)`$ matches Cao–Yang–Shi–Wang (`arXiv:1307.2023`, eqs. (4.3)–(4.5)) entry-by-entry at $`\alpha^- = (\eta, \frac{\pi}{2}+\frac{\mathrm{i}s}{2}, \frac{\pi}{6}+\frac{\mathrm{i}s}{2})`$, $`\alpha^+ = -\alpha^-`$. Jacobi duplication (`K_cysw_pole_cancellation`) eliminates all $`\vartheta_2, \vartheta_4`$ denominators, making $`T_L^{\mathrm{cysw}}(u; p)`$ entire in $`u`$, holomorphic in $`\tau = p^{1/2}`$ on $`|\tau| < 1`$, and $`\det(T_L^{\mathrm{cysw}} - \Lambda_L^{\mathrm{cysw}} I)`$ holomorphic in $`p`$ on $`|p| < 1`$.
2. **Closed $`\Lambda_0^{\mathrm{cysw}}`$ and All-$`L`$ Homogeneous ($`c = 0`$) CYSW $`T`$–$`Q`$ System:**
   At $`L = 0`$, the $`3\eta = \pi`$ Jacobi ideal identity (`F0_vanishing_theta_ideal`) establishes closed $`\Lambda_0^{\mathrm{cysw}}(u; p)`$. Bulk scalar multiplication (`cysw_TQ_bulk_step`, `cysw_Delta_bulk_step`) proves both the quadratic $`\Delta_L`$ functional equation and the homogeneous ($`c = 0`$) CYSW $`T`$–$`Q`$ relation for every $`L \ge 1`$.
3. **Six-Vertex Base ($`p = 0`$), All-$`L`$ Jacobian Non-Singularity, and Analytic Continuation:**
   Starting from the $`p = 0`$ base (`arXiv:2008.03220` Prop. 4.6), any commuting Puiseux eigenvalue branch $`\lambda_{\mathrm{true}}(u; \zeta)`$ ($`\zeta = \tau^{1/N}`$) converging to $`\Lambda_L^{\mathrm{6V}}(u)`$ satisfies $`\lambda_{\mathrm{true}} - \Lambda_L^{\mathrm{cysw}} = \frac{\vartheta_1(2u,p)\vartheta_1(2u+4\eta,p)}{4p^{1/2}} g(u; \zeta)`$ with $`g(\cdot; \zeta) \in \Theta_{2L-2}^{\mathrm{even}}(p)`$ ($`\dim = L`$, $`g \to 0`$ as $`\zeta \to 0`$). Under hierarchical asymptotics $`u_r = \mathrm{i}(L-r)R`$, Abel summation and the strict rearrangement inequality (`abel_sum_identity`, `distinct_prefix_sum_le`, `antidiagonal_sum_strict_max`) prove the linearized $`L \times L`$ Jacobian $`J_L^{\mathrm{6V}}`$ is non-singular for every $`L \ge 1`$. By the Holomorphic Implicit Function Theorem and the identity theorem, Conjecture 5.1 holds identically on $`|p| < 1`$ and $`\mathbb{C}^{L+1}`$.
4. **Closed-Form Low-$`L`$ Eigenvectors & Boundary Structures:**
   Gives explicit eigenvectors $`|\Psi_1\rangle`$, $`|\Psi_2\rangle`$, $`|\Psi_3\rangle`$, 2D Krylov construction of $`|\Psi_4\rangle`$ from $`|\Psi_2\rangle \otimes |\Psi_2\rangle`$, 1-site boundary reductions at $`u_L^*`$ and $`u_R^*`$, and singlet fusion $`L \to L-2`$.

In [`SUSY8VertexStrip.lean`](SUSY8VertexStrip.lean) (1,231 lines, **306 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Lean Symbol | Mathematical Role |
|---|---|
| `K_reflection_sum`, `K_reflection_prod` | Boundary reflection sum and determinant identities |
| `singlet_fusion_step`, `singlet_fusion_susy` | Exact singlet fusion step $`L \to L-2`$ |
| `T1_scattering_eigenstate`, `L2_scattering_factorization`, `bqKZ_implies_eigenstate_L2` | Scattering factorization and bqKZ sufficiency |
| `F0_vanishing_theta_ideal`, `K_cysw_pole_cancellation` | $`3\eta = \pi`$ ideal vanishing and duplication pole cancellation |
| `cysw_TQ_bulk_step`, `cysw_Delta_bulk_step` | All-$`L`$ inductive steps for $`c=0`$ $`T`$–$`Q`$ and $`\Delta_L`$ |
| `abel_sum_identity`, `distinct_prefix_sum_le`, `antidiagonal_sum_strict_max` | All-$`L`$ strict anti-diagonal dominance of $`J_L^{\mathrm{6V}}`$ |

---

## Repository Contents

- [`SUSY8VertexStrip.lean`](SUSY8VertexStrip.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (`exit 0`, Conjecture 5.1 up to $`L=6`$).
- [`paper/susy_8v_strip.tex`](paper/susy_8v_strip.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean SUSY8VertexStrip.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
