module

public import Mathlib
public import TelekFeliuProof

/-!
# A 5-Reaction Counterexample to the Telek–Feliu Contractibility Conjecture

Solution file. The definitions are those of `Challenge.lean`, character for character
(module `TelekFeliuProof.Defs`); every theorem of `Challenge.lean` is restated here and proved.
The proofs live in the library `TelekFeliuProof`.
-/

@[expose] public section

namespace TelekFeliu

/-- `N5` has stoichiometric rank one. -/
theorem N5_rank_one : N5.stoich.rank = 1 := by
  exact TelekFeliuProof.N5_rank_one

/-- `(1, 1, 1)` is a positive conservation law, so `N5` is conservative (hence dissipative). -/
theorem N5_conservative : Matrix.vecMul ![1, 1, 1] N5.stoich = 0 := by
  exact TelekFeliuProof.N5_conservative

/-- `W5` is a conservation matrix: `W5 * N = 0`. -/
theorem W5_conservation : W5 * N5.stoich = 0 := by
  exact TelekFeliuProof.W5_conservation

/-- No relevant boundary steady states: a boundary point of a compatibility class that
meets the positive orthant is never a steady state. -/
theorem N5_no_relevant_boundary_steady_states (κ : Fin 5 → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (hb : ∃ i, x i = 0)
    (hrel : ∃ z : Fin 3 → ℝ, (∀ i, 0 < z i) ∧ W5.mulVec z = W5.mulVec x) :
    ¬ N5.IsSteadyState κ x := by
  exact TelekFeliuProof.N5_no_relevant_boundary_steady_states κ hκ x hx hb hrel

/-- The columns of `E5` are steady-state fluxes. -/
theorem E5_flux : N5.stoich * E5 = 0 := by
  exact TelekFeliuProof.E5_flux

/-- The columns of `E5` generate the flux cone; positive fluxes have positive coefficients. -/
theorem E5_generates (v : Fin 5 → ℝ) (hv : ∀ j, 0 ≤ v j) (hN : N5.stoich.mulVec v = 0) :
    (∃ lam : Fin 6 → ℝ, (∀ k, 0 ≤ lam k) ∧ E5.mulVec lam = v) ∧
    ((∀ j, 0 < v j) → ∃ lam : Fin 6 → ℝ, (∀ k, 0 < lam k) ∧ E5.mulVec lam = v) := by
  exact TelekFeliuProof.E5_generates v hv hN

/-- Each column of `E5` is extreme: if it is `u + w` with `u` a flux and `w ≥ 0`, then
`u` is a multiple of it. With `E5_generates`, the columns are exactly the extreme rays. -/
theorem E5_extreme (k : Fin 6) (u w : Fin 5 → ℝ) (hu : ∀ j, 0 ≤ u j) (hw : ∀ j, 0 ≤ w j)
    (hNu : N5.stoich.mulVec u = 0) (huw : ∀ j, u j + w j = E5 j k) :
    ∃ t : ℝ, ∀ j, u j = t * E5 j k := by
  exact TelekFeliuProof.E5_extreme k u w hu hw hNu huw

/-- The critical polynomial is `∑ critCoeff k i * lam k * h i` (13 of the 18 coefficients are nonzero). -/
theorem crit5_eq (h : Fin 3 → ℝ) (lam : Fin 6 → ℝ) :
    crit5 h lam = ∑ k, ∑ i, (critCoeff k i : ℝ) * lam k * h i := by
  exact TelekFeliuProof.crit5_eq h lam

/-- Strict separating hyperplane: `v · α ≤ 0` on positive exponents, `v · β ≥ 0` on
negative exponents, with strict inequality for at least one negative exponent. -/
theorem N5_strict_separating_hyperplane :
    (∀ k i, 0 < critCoeff k i → sepLam k + sepH i ≤ 0) ∧
    (∀ k i, critCoeff k i < 0 → 0 ≤ sepLam k + sepH i) ∧
    (∃ k i, critCoeff k i < 0 ∧ 0 < sepLam k + sepH i) := by
  exact TelekFeliuProof.N5_strict_separating_hyperplane

/-- Closure property: in the positive orthant, `{crit5 ≤ 0} ⊆ closure {crit5 < 0}`
(the reverse inclusion is continuity). -/
theorem N5_closure_property (h : Fin 3 → ℝ) (lam : Fin 6 → ℝ) (hh : ∀ i, 0 < h i)
    (hl : ∀ k, 0 < lam k) (hq : crit5 h lam ≤ 0) :
    (h, lam) ∈ closure {z : (Fin 3 → ℝ) × (Fin 6 → ℝ) |
      (∀ i, 0 < z.1 i) ∧ (∀ k, 0 < z.2 k) ∧ crit5 z.1 z.2 < 0} := by
  exact TelekFeliuProof.N5_closure_property h lam hh hl hq

/-- The multistationarity region of `N5` is nonempty. -/
theorem N5_Omega_nonempty : (N5.Omega W5).Nonempty := by
  exact TelekFeliuProof.N5_Omega_nonempty

/-- **Main theorem.** The multistationarity region of `N5`, with the subspace topology
of `ℝ⁵ × ℝ²`, is not contractible. -/
theorem N5_not_contractible : ¬ ContractibleSpace ↥(N5.Omega W5) := by
  exact TelekFeliuProof.N5_not_contractible

end TelekFeliu
