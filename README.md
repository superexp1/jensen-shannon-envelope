# Sharp 3D Universal Jensen–Shannon–Hellinger–Triangular Lower Envelope (Lean 4)

[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1%20%7C%20v4.37.0--rc2-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-zero%20sorry-brightgreen)](https://github.com/leanprover-community/mathlib4)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

Formally verified in Lean 4 / Mathlib with **zero `sorry`**, **zero warnings**, and **standard axioms only** (`[propext, Classical.choice, Quot.sound]`), tested on both Lean `v4.33.1` and Lean `v4.37.0-rc2`.

## Main Theorem

For every pair of probability distributions $(P, Q)$ (proved for arbitrary finite nonnegative weights $p, q : \iota \to \mathbb{R}_{\ge 0}$, and holding on any measurable space via its scalar kernel on $r = \frac{|p - q|}{p + q} \in [0, 1]$):

$$D_{\mathrm{JS}}(P, Q) \;\ge\; (2\ln 2 - 1)\,H^2(P, Q) + (1 - \ln 2)\,\Delta(P, Q),$$

where:
- $D_{\mathrm{JS}}(P, Q) = \frac{1}{2}\sum_i \left(p_i \ln\frac{2p_i}{p_i+q_i} + q_i \ln\frac{2q_i}{p_i+q_i}\right) \in [0, \ln 2]$ is the Jensen–Shannon divergence (in nats),
- $H^2(P, Q) = \sum_i \left(\frac{p_i + q_i}{2} - \sqrt{p_i q_i}\right) \in [0, 1]$ is the squared Hellinger divergence,
- $\Delta(P, Q) = \sum_i \frac{(p_i - q_i)^2}{2(p_i + q_i)} \in [0, 1]$ is the Le Cam / triangular discrimination.

### Simultaneous Dominance Over Topsøe's Classical Bounds

Because $\frac{1}{2}\Delta \le H^2 \le \Delta$ and both weights $2\ln 2 - 1 > 0$ and $1 - \ln 2 > 0$ are positive, this single 3D envelope **simultaneously dominates both** of Topsøe's classical lower bounds (strictly on the interior, with equality at $P = Q$ and $P \perp Q$):

$$\max\!\left(\frac{1}{2}\Delta(P, Q),\; (\ln 2)\,H^2(P, Q)\right) \;\le\; (2\ln 2 - 1)\,H^2(P, Q) + (1 - \ln 2)\,\Delta(P, Q) \;\le\; D_{\mathrm{JS}}(P, Q),$$

matching the exact Fisher-information quadratic at $P = Q$ and attaining exact equality $\ln 2 = \ln 2$ at disjoint supports $P \perp Q$. Both dominance inequalities are formally proved alongside the main theorem.

![Scalar Jensen-Shannon divergence, 3D lower envelope, and Topsøe bounds on r in [0, 1]](figures/js-envelope.svg)
*Scalar form on $r \in [0, 1]$. The envelope touches the Jensen–Shannon curve at both ends, $r = 0$ ($P = Q$) and $r = 1$ (disjoint supports), and lies above both classical bounds $\Delta/2$ and $(\ln 2)H^2$.*

### Proof Idea

Writing $s = (1 - r^2)^{-1/2} \ge 1$, the second derivative of the scalar residual $f(r)$ factors identically as
$$f''(r) = -(s - 1)\big((2\ln 2 - 1)s^2 + (2\ln 2 - 2)s + (2\ln 2 - 2)\big),$$
which has a unique sign change $r_0 \in (0, 1)$: $f$ is convex and increasing from $f(0) = f'(0) = 0$ on $[0, r_0]$, and concave with $f(r_0) \ge 0$ and $f(1) = 0$ on $[r_0, 1]$.

## Exported Theorems

| Theorem | Statement | Location |
|---|---|---|
| `js_ge_hellinger_add_triangular_scalar` | Exact scalar inequality on $r \in [0, 1]$ | [`JensenShannonEnvelope.lean`](JensenShannonEnvelope.lean) |
| `js_ge_hellinger_add_triangular_finset` | Universal finite-space $f$-divergence inequality | [`JensenShannonEnvelope.lean`](JensenShannonEnvelope.lean) |
| `js_envelope_dominates_half_triangular` | Dominance over Topsøe's $\frac{1}{2}\Delta(P, Q)$ lower bound | [`JensenShannonEnvelope.lean`](JensenShannonEnvelope.lean) |
| `js_envelope_dominates_log2_hellinger` | Dominance over Topsøe's $(\ln 2)\,H^2(P, Q)$ lower bound | [`JensenShannonEnvelope.lean`](JensenShannonEnvelope.lean) |

## Verification

```bash
lake exe cache get
lake build JensenShannonEnvelope
lake env lean Audit.lean
```

## License

Copyright 2026 **Superexponential AI Labs**. Licensed under the [Apache License, Version 2.0](LICENSE).
