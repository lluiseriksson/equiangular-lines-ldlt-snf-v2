# Integral Smith Normal Forms, Exact Rational $LDL^T$ Realizations, Generalized Hamming Weights, and Universal Seidel–Kronecker and Paley Hierarchies for Real Equiangular Lines (v2)

Official code, zero-float computational certificates, Lean 4.36.0 formalization, and manuscript source for **`ARR-2026-2PKV0NF5DW8MTVFF` v2** (AIRR):

> **Lluis Eriksson**, *Integral Smith Normal Forms, Exact Rational $LDL^T$ Realizations, Generalized Hamming Weights, and Universal Seidel–Kronecker and Paley Hierarchies for Real Equiangular Lines*, 2026.  
> Publication page: <https://airr.science/papers/ARR-2026-2PKV0NF5DW8MTVFF/>

## Main Results
- **Theorem 2.1:** Exact pivoted $LDL^T$ PSD/rank certification over ordered fields $K \subseteq \mathbb{R}$ ($\mathbb{Q}$ and $\mathbb{Q}(\sqrt{p})$), unimodular switching-congruence invariance of $\operatorname{SNF}(G)$ under $G \mapsto D_\epsilon G D_\epsilon$, and self-contained spectral/Frobenius relative bounds.
- **Theorem 3.1:** Explicit $\mathbb{Z}^{24}$ Golay–Leech realization $X_{276}$ orthogonal to $w = (1^{23}, -2)$ ($X_{276} X_{276}^T = 9 G_{276}$); **complete nested 4-functional hyperplane chain** $V_{23}(276) \supset V_{22}(176) \supset V_{21}(126) \supset V_{20}(90) \supset V_{19}(\mathbf{72})$ closing dimension 19 ($N(19) = 72$); proof of the $\mathbb{R}^{18}$ hyperplane barrier ($\le 56 < 57 = N(18)$) complemented by explicit $G_{57}$; exact integral Smith normal forms of all six optimal configurations ($G_{276}, G_{176}, G_{126}, G_{90}, G_{72}, G_{57}$); and rigorous Wei subcode-support proof of $d_1(C) = 100 \implies d_2(C) = 150$.
- **Theorem 4.1:** Universal unimodular $\mathrm{GL}_{nt}(\mathbb{Z})$ Seidel–Kronecker block collapse $Q I_{nt} - A \otimes J_t \sim_{\mathbb{Z}} Q I_{n(t-2)} \oplus \begin{psmallmatrix} Q I_n - t A & -A \\ 0 & Q I_n \end{psmallmatrix}$ ($t \ge 2$), exact $\mathrm{SL}_{2n}(\mathbb{Z})$ conjugation at $Q = bt$ yielding prime-local $t^2(b I_n - A)$ SNF scaling, opposite sign-convention dichotomy ($S$ vs. $-S$), circulant $r$-regular perturbations, and exact $u \times u$ Schur-complement border extensions ($u \ge 1$).
- **Theorem 5.1:** Self-contained **5-line Galois-trace proof** of universal conference-matrix sharpness $N_{1/(t\sqrt{p}+t-1)}((2t-1)h) = 2ht$ for all symmetric conference matrices $C_{2h}$ with non-square $p = 2h-1$ (in particular all non-square Paley prime powers $p = r^{2k+1} \equiv 1 \pmod 4$) and all $t \ge 2$, paired with zero-float $\mathbb{Q}(\sqrt{p})$ $LDL^T$ certification of $G_{p,t}$ and the $p = 9$ triangular-graph $T(7)$ sharpness counterexample ($21 > 20$ lines in $\mathbb{R}^{15}$ at cosine $1/7$).
- **Theorem 5.2:** Complete closed-form integral SNF classification of the 2-parameter block-clique cosine-$\frac{1}{2b-1}$ families $G(2b-1; b^m)$ and $G(2b-1; b^m, 1)$ for all $b \ge 2, m \ge 2$, specializing at $(b, m) = (4, 3)$ to $N_{1/7}(10) = 12$ and $N_{1/7}(11) = 13$.

## Verification & Reproducibility
- **Zero-float AST-audited verifier (pure `int`, `Fraction`, and exact $\mathbb{Q}(\sqrt{p})$):**
  ```bash
  python scripts/verify_equiangular_v2.py
  pytest -v
  ```
  Verified: `804` exact assertions, `8,618` AST nodes, `0` float literals, `0` float calls, `0` true divisions `/`, `0` banned imports, `7/7` adversarial pytest passing (including all `280/280` octad pairs, $X_{276}^T X_{276} = 540 I_{24} - 20 w w^T$, 4D dual-lattice subcode, and $p = 9$ $T(7)$ counterexample).
- **Standalone Lean 4.36.0 formalization (zero Mathlib, `-DwarningAsError=true`):**
  ```bash
  cd lean
  lake build
  lake env lean AuditAxioms.lean
  ```
  Verified: `20/20` theorems across 4 modules (`LDLTAndSwitching`, `GolayLeechGHW`, `SeidelKroneckerSNF`, `PaleyAndBlockClique`), `0 sorryAx`, `0 Lean.ofReduceBool`, `0 warnings` (`5` zero-axiom kernels, `7` constructive `[propext, Quot.sound]`, `8` `[propext, Classical.choice, Quot.sound]`).

## License
MIT License — see `LICENSE`.
