module

public import Mathlib

/-!
# A 5-Reaction Counterexample to the Telek–Feliu Contractibility Conjecture

Statement file. Every theorem body is `sorry` here and is proved in `Solution.lean`.

**Source.** M. L. Telek and E. Feliu, *Topological descriptors of the parameter region of
multistationarity: Deciding upon connectivity*, PLOS Comput. Biol. 19(3): e1010970 (2023).
Their Theorems 2 and 3 show that the multistationarity region of a conservative (more
generally, dissipative) mass-action network without relevant boundary steady states is path
connected when the support of its critical polynomial has a strict separating hyperplane.
In the Discussion they write:

> "We conjecture that when this is the case, the multistationarity region is contractible,
> and hence topologically very simple (for example, it has no holes)."

**Content.** The network `N5` below satisfies every hypothesis; its region is not contractible.

| Hypothesis of Theorems 2 and 3              | Lean statement                           |
|---------------------------------------------|------------------------------------------|
| mass-action kinetics, steady states         | `Network.rate`, `Network.IsSteadyState`  |
| conservative, hence dissipative             | `N5_conservative`                        |
| `W` row reduced, of full rank, `W N = 0`    | `W5`, `W5_conservation`, `N5_rank_one`   |
| no relevant boundary steady states          | `N5_no_relevant_boundary_steady_states`  |
| extreme rays of the flux cone               | `E5_flux`, `E5_generates`, `E5_extreme`  |
| critical polynomial `(-1)^s det M(h, lam)`  | `crit5`, `crit5_eq`                      |
| strict separating hyperplane of its support | `N5_strict_separating_hyperplane`        |
| closure property (a conclusion of Thm 3)    | `N5_closure_property`                    |
| multistationarity region `Ω`                | `Network.Omega`, `N5_Omega_nonempty`     |
| conjectured conclusion fails                | `N5_not_contractible`                    |

**Conventions.** `Network.Omega` is the set of `(κ, c)` with `κ > 0` for which `N v(κ, x) = 0`,
`W x = c` has at least two positive solutions, with the subspace topology of `ℝ^r × ℝ^{n-s}`.
A strict separating hyperplane `(v, a)` satisfies `v · α ≤ a` on exponents of positive
coefficients, `v · β ≥ a` on exponents of negative coefficients, and `v · β > a` for some
negative exponent; the exponent of `lam k * h i` is `e_k + e_i`.

**Not formalized.** Theorems 2 and 3 of Telek and Feliu themselves, and hence path
connectedness of `Ω`; the statements below verify their hypotheses for `N5`.
-/

@[expose] public section

namespace TelekFeliu

/-- A reaction network with `n` species and `r` reactions: reaction `j` consumes
`reactant j i` and produces `product j i` molecules of species `i`. -/
structure Network (n r : ℕ) where
  reactant : Fin r → Fin n → ℕ
  product : Fin r → Fin n → ℕ

namespace Network

variable {n r : ℕ} (N : Network n r)

/-- Stoichiometric matrix `N`: net production of species `i` by reaction `j`. -/
noncomputable def stoich : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j => (N.product j i : ℝ) - (N.reactant j i : ℝ)

/-- Mass-action rate `v_j(κ, x) = κ_j ∏_i x_i ^ (reactant j i)`. -/
noncomputable def rate (κ : Fin r → ℝ) (x : Fin n → ℝ) (j : Fin r) : ℝ :=
  κ j * ∏ i, x i ^ N.reactant j i

/-- `x` is a steady state of `ẋ = N v(κ, x)`. -/
def IsSteadyState (κ : Fin r → ℝ) (x : Fin n → ℝ) : Prop :=
  N.stoich.mulVec (N.rate κ x) = 0

/-- The multistationarity region for the conservation matrix `W`: all `(κ, c)` with
`κ > 0` for which `N v(κ, x) = 0`, `W x = c` has at least two positive solutions. -/
def Omega {s : ℕ} (W : Matrix (Fin s) (Fin n) ℝ) : Set ((Fin r → ℝ) × (Fin s → ℝ)) :=
  {p | (∀ j, 0 < p.1 j) ∧ ∃ x y : Fin n → ℝ, x ≠ y ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
    W.mulVec x = p.2 ∧ W.mulVec y = p.2 ∧ N.IsSteadyState p.1 x ∧ N.IsSteadyState p.1 y}

/-- Jacobian of `x ↦ N v(κ, x)` in convex parameters: `N diag(v) Aᵀ diag(h)`, where
`A` is the reactant matrix, `v` the steady-state flux and `h = 1/x`. -/
noncomputable def jac (v : Fin r → ℝ) (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  N.stoich * Matrix.diagonal v * (Matrix.of fun j i => (N.reactant j i : ℝ)) * Matrix.diagonal h

end Network

/-- The network `N5` on species `(K, X, Y)`:
`2K+3X+Y → 3K+X+2Y`, `K+2X+3Y → 2K+4Y`, `3X → K+X+Y`, `K+3X+6Y → 5X+5Y`, `K+Y → 2X`. -/
def N5 : Network 3 5 where
  reactant := ![![2, 3, 1], ![1, 2, 3], ![0, 3, 0], ![1, 3, 6], ![1, 0, 1]]
  product := ![![3, 1, 2], ![2, 0, 4], ![1, 1, 1], ![0, 5, 5], ![0, 2, 0]]

/-- Row-reduced conservation matrix of `N5`: `c₁ = K - Y`, `c₂ = X + 2Y`. -/
noncomputable def W5 : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, -1; 0, 1, 2]

/-- Nonnegative generators of `ker N`: column `k` pairs one of the first three
reactions with one of the last two. The steady-state fluxes are `E5 *ᵥ lam`, `lam > 0`. -/
noncomputable def E5 : Matrix (Fin 5) (Fin 6) ℝ :=
  !![1, 1, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0; 0, 0, 0, 0, 1, 1; 1, 0, 1, 0, 1, 0; 0, 1, 0, 1, 0, 1]

/-- The critical polynomial `(-1)^s det M(h, lam)` of `N5` (`s = rank N = 1`): rows 1, 2
of the Jacobian (the pivots of `W5`) are replaced by the rows of `W5`. -/
noncomputable def crit5 (h : Fin 3 → ℝ) (lam : Fin 6 → ℝ) : ℝ :=
  -Matrix.det (Matrix.of ![W5 0, W5 1, N5.jac (E5.mulVec lam) h 2])

/-- Coefficient of the monomial `lam k * h i` of the critical polynomial. -/
def critCoeff : Fin 6 → Fin 3 → ℤ :=
  ![![-1, 0, 5], ![-1, 6, 0], ![0, -2, 3], ![0, 4, -2], ![1, 0, 6], ![1, 6, 1]]

/-- The separating vector `v = (sepH, sepLam)`, with threshold `a = 0`. -/
def sepH : Fin 3 → ℤ := ![1, 0, 0]
/-- See `sepH`. -/
def sepLam : Fin 6 → ℤ := ![0, 0, 0, 0, -1, -1]

/-- `N5` has stoichiometric rank one. -/
theorem N5_rank_one : N5.stoich.rank = 1 := by
  sorry

/-- `(1, 1, 1)` is a positive conservation law, so `N5` is conservative (hence dissipative). -/
theorem N5_conservative : Matrix.vecMul ![1, 1, 1] N5.stoich = 0 := by
  sorry

/-- `W5` is a conservation matrix: `W5 * N = 0`. -/
theorem W5_conservation : W5 * N5.stoich = 0 := by
  sorry

/-- No relevant boundary steady states: a boundary point of a compatibility class that
meets the positive orthant is never a steady state. -/
theorem N5_no_relevant_boundary_steady_states (κ : Fin 5 → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (hb : ∃ i, x i = 0)
    (hrel : ∃ z : Fin 3 → ℝ, (∀ i, 0 < z i) ∧ W5.mulVec z = W5.mulVec x) :
    ¬ N5.IsSteadyState κ x := by
  sorry

/-- The columns of `E5` are steady-state fluxes. -/
theorem E5_flux : N5.stoich * E5 = 0 := by
  sorry

/-- The columns of `E5` generate the flux cone; positive fluxes have positive coefficients. -/
theorem E5_generates (v : Fin 5 → ℝ) (hv : ∀ j, 0 ≤ v j) (hN : N5.stoich.mulVec v = 0) :
    (∃ lam : Fin 6 → ℝ, (∀ k, 0 ≤ lam k) ∧ E5.mulVec lam = v) ∧
    ((∀ j, 0 < v j) → ∃ lam : Fin 6 → ℝ, (∀ k, 0 < lam k) ∧ E5.mulVec lam = v) := by
  sorry

/-- Each column of `E5` is extreme: if it is `u + w` with `u` a flux and `w ≥ 0`, then
`u` is a multiple of it. With `E5_generates`, the columns are exactly the extreme rays. -/
theorem E5_extreme (k : Fin 6) (u w : Fin 5 → ℝ) (hu : ∀ j, 0 ≤ u j) (hw : ∀ j, 0 ≤ w j)
    (hNu : N5.stoich.mulVec u = 0) (huw : ∀ j, u j + w j = E5 j k) :
    ∃ t : ℝ, ∀ j, u j = t * E5 j k := by
  sorry

/-- The critical polynomial is `∑ critCoeff k i * lam k * h i` (13 of the 18 coefficients are nonzero). -/
theorem crit5_eq (h : Fin 3 → ℝ) (lam : Fin 6 → ℝ) :
    crit5 h lam = ∑ k, ∑ i, (critCoeff k i : ℝ) * lam k * h i := by
  sorry

/-- Strict separating hyperplane: `v · α ≤ 0` on positive exponents, `v · β ≥ 0` on
negative exponents, with strict inequality for at least one negative exponent. -/
theorem N5_strict_separating_hyperplane :
    (∀ k i, 0 < critCoeff k i → sepLam k + sepH i ≤ 0) ∧
    (∀ k i, critCoeff k i < 0 → 0 ≤ sepLam k + sepH i) ∧
    (∃ k i, critCoeff k i < 0 ∧ 0 < sepLam k + sepH i) := by
  sorry

/-- Closure property: in the positive orthant, `{crit5 ≤ 0} ⊆ closure {crit5 < 0}`
(the reverse inclusion is continuity). -/
theorem N5_closure_property (h : Fin 3 → ℝ) (lam : Fin 6 → ℝ) (hh : ∀ i, 0 < h i)
    (hl : ∀ k, 0 < lam k) (hq : crit5 h lam ≤ 0) :
    (h, lam) ∈ closure {z : (Fin 3 → ℝ) × (Fin 6 → ℝ) |
      (∀ i, 0 < z.1 i) ∧ (∀ k, 0 < z.2 k) ∧ crit5 z.1 z.2 < 0} := by
  sorry

/-- The multistationarity region of `N5` is nonempty. -/
theorem N5_Omega_nonempty : (N5.Omega W5).Nonempty := by
  sorry

/-- **Main theorem.** The multistationarity region of `N5`, with the subspace topology
of `ℝ⁵ × ℝ²`, is not contractible. -/
theorem N5_not_contractible : ¬ ContractibleSpace ↥(N5.Omega W5) := by
  sorry

end TelekFeliu
