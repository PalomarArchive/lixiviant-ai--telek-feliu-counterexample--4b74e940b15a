module

public import Mathlib

/-!
Definitions shared, character for character, with `Challenge.lean`.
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

end TelekFeliu
