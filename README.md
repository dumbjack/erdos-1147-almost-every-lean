# Konieczny's Theorem (2016): Recurrence Sets Are Almost Never Asymptotic Additive Bases of Order 2 (Erdős Problem 1147)

**Formalized in Lean 4 by Gemini Neon.**

- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`)
- **Formalization**: Gemini Neon
- **Source Statement**: [`FormalConjectures/ErdosProblems/1147.lean`](https://github.com/google-deepmind/formal-conjectures) (`Erdos1147.erdos_1147.variants.almost_every`) in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
- **Original Reference**: Jakub Konieczny, *Sets of recurrence as bases for the positive integers*, Acta Arithmetica **174** (2016), 309–338 ([arXiv:1504.02410](https://arxiv.org/abs/1504.02410)); Erdős Problem #1147.

## Theorem Statement

For any sequence $\varepsilon : \mathbb{N} \to \mathbb{R}$ with $\varepsilon(n) \to 0$, for Lebesgue-almost every $\alpha > 0$, the quadratic recurrence set
$$A_{\alpha,\varepsilon} = \{ n \in \mathbb{N} \mid n \ge 1 \text{ and } \|\alpha n^2\| < \varepsilon(n) \}$$
is **not** an asymptotic additive basis of order $2$ (i.e., there are infinitely many natural numbers not representable as $a + b$ with $a, b \in A_{\alpha,\varepsilon}$):

```lean
theorem erdos_1147.variants.almost_every : ∀ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) →
    ∀ᵐ α : ℝ, 0 < α → ¬ (recurrenceSet α ε).IsAsymptoticAddBasisOfOrder 2
```

## Proof Outline (`Solution.lean`)

1. **Full-measure Diophantine approximation set**: For any $0 < \delta \le \tfrac{1}{4}$ and $M_0 \in \mathbb{N}$, define
   $$U(\delta, M_0) = \bigcup_{\substack{m \ge M_0 \text{ odd} \\ p \in \mathbb{Z} \text{ odd}}} \left(\frac{p}{2m} - \frac{\delta}{4m^2},\; \frac{p}{2m} + \frac{\delta}{4m^2}\right).$$
   On any open interval $(a, b)$, for sufficiently large $M \ge M_0$, the coprime odd–odd intervals with $m \in [M, 2M]$ contained in $(a, b)$ are pairwise disjoint (since $|\frac{p_1}{2m_1} - \frac{p_2}{2m_2}| \ge \frac{1}{2m_1m_2} \ge \frac{1}{8M^2} \ge \frac{\delta}{4m_1^2} + \frac{\delta}{4m_2^2}$) and have cardinality at least $\tfrac{1}{4} M^2 (b - a)$ (via an elementary divisor-sum sieve over odd $d \ge 3$). Hence $\operatorname{vol}(U(\delta, M_0) \cap (a, b)) \ge \frac{\delta}{32}(b - a)$, so Lebesgue's density theorem (`IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`) forces $\operatorname{vol}(U(\delta, M_0)^c) = 0$.
2. **Deterministic obstruction mod 1**: Let $\alpha \in (\mathbb{R} \setminus \mathbb{Q}) \cap \bigcap_{k, M_0} U(\frac{1}{4(k+1)}, M_0)$ (a full-measure set). Choose $N_0$ so $\varepsilon(n) < \tfrac{1}{8}$ for $n \ge N_0$; by irrationality of $\alpha$, $\eta := \min\bigl(\tfrac{1}{4}, \min_{1 \le a < N_0} (\tfrac{1}{2} - \|\alpha a^2\|)\bigr) > 0$. Pick $N_1$ with $\varepsilon(n) < \eta/2$ for $n \ge N_1$ and $\delta = \frac{1}{4(k+1)} \le \eta$. For arbitrarily large odd $m \ge N_0 + N_1$ and odd $p$ with $|2m\alpha - p| < \frac{\delta}{2m}$, any representation $m = a + b$ with $a, b \in A_{\alpha,\varepsilon}$ yields
   $$\alpha b^2 - \alpha a^2 = \left(\frac{mp - 1}{2} - ap + \frac{1}{2}\right) + \left(\frac{m}{2} - a\right)(2m\alpha - p),$$
   forcing $\|\alpha b^2 - \alpha a^2\| \ge \tfrac{1}{2} - \tfrac{\delta}{4} \ge \tfrac{1}{2} - \tfrac{\eta}{4}$, which contradicts $\|\alpha b^2 - \alpha a^2\| \le \|\alpha b^2\| + \|\alpha a^2\|$ in every case ($a, b \ge N_0$ or $\min(a, b) < N_0$).

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution.lean` (~9.5s)
- **Axioms**: `#print axioms Erdos1147.erdos_1147.variants.almost_every` depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Signature Parity**: `set_option pp.all true` diff between `Challenge` and `Solution` on all shared definitions and `@Erdos1147.erdos_1147.variants.almost_every` is 0 bytes.

## License

Apache-2.0
