module

public import Mathlib
public import TelekFeliuProof.Main

/-!
Verification of the hypotheses of Telek and Feliu for `N5`: rank, conservation law,
absence of relevant boundary steady states, critical polynomial, separating hyperplane.
-/

@[expose] public section

open Set
set_option linter.unusedSimpArgs false

noncomputable section

namespace TelekFeliuProof

open TelekFeliu

/-! ## Structure of the network -/

theorem N5_stoich_eq :
    N5.stoich = Matrix.vecMulVec ![1, -2, 1] ![1, 1, 1, -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Network.stoich, N5, Matrix.vecMulVec] <;> norm_num

theorem N5_rank_one : N5.stoich.rank = 1 := by
  apply le_antisymm
  · rw [N5_stoich_eq]; exact Matrix.rank_vecMulVec_le _ _
  · have h : (!![(1 : ℝ), 0, 0] * N5.stoich * !![(1 : ℝ); 0; 0; 0; 0])
        = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [N5_stoich_eq]
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.vecMulVec, Fin.sum_univ_three, Fin.sum_univ_five,
        Matrix.vecHead]
    have h1 := Matrix.rank_mul_le_left (!![(1 : ℝ), 0, 0] * N5.stoich) !![(1 : ℝ); 0; 0; 0; 0]
    have h2 := Matrix.rank_mul_le_right !![(1 : ℝ), 0, 0] N5.stoich
    rw [h, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1.trans h2

theorem N5_conservative : Matrix.vecMul ![1, 1, 1] N5.stoich = 0 := by
  rw [N5_stoich_eq]
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Matrix.vecMulVec, Fin.sum_univ_three] <;> norm_num

theorem W5_conservation : W5 * N5.stoich = 0 := by
  rw [N5_stoich_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W5, Matrix.mul_apply, Matrix.vecMulVec, Fin.sum_univ_three]

/-! ## No relevant boundary steady states -/

theorem N5_no_relevant_boundary_steady_states (κ : Fin 5 → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (hb : ∃ i, x i = 0)
    (hrel : ∃ z : Fin 3 → ℝ, (∀ i, 0 < z i) ∧ W5.mulVec z = W5.mulVec x) :
    ¬ N5.IsSteadyState κ x := by
  rw [steady_iff]
  obtain ⟨z, hz, hW⟩ := hrel
  obtain ⟨h0, h1⟩ := (W5_iff z _).mp hW
  have e0 : (W5.mulVec x) 0 = x 0 - x 2 := by
    simp [W5, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
  have e1 : (W5.mulVec x) 1 = x 1 + 2 * x 2 := by
    simp [W5, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [e0] at h0
  rw [e1] at h1
  have hT : 0 < x 1 + 2 * x 0 := by linarith [hz 0, hz 1]
  have hC : 0 < x 1 + 2 * x 2 := by linarith [hz 1, hz 2]
  unfold Fs
  intro hF
  rcases eq_or_lt_of_le (hx 1) with hX | hX
  · rw [← hX] at hF hT hC
    have hK : 0 < x 0 := by linarith
    have hY : 0 < x 2 := by linarith
    have := mul_pos (mul_pos (hκ 4) hK) hY
    nlinarith
  · have hO : 0 < κ 2 * x 1 ^ 3 := mul_pos (hκ 2) (pow_pos hX 3)
    obtain ⟨i, hi⟩ := hb
    fin_cases i
    · have h : x 0 = 0 := hi
      rw [h] at hF; nlinarith
    · have h : x 1 = 0 := hi
      linarith
    · have h : x 2 = 0 := hi
      rw [h] at hF; nlinarith

/-! ## Critical polynomial and separating hyperplane -/

theorem E5_flux : N5.stoich * E5 = 0 := by
  rw [N5_stoich_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E5, Matrix.mul_apply, Matrix.vecMulVec, Fin.sum_univ_five]

theorem E5_mulVec (lam : Fin 6 → ℝ) :
    E5.mulVec lam = ![lam 0 + lam 1, lam 2 + lam 3, lam 4 + lam 5, lam 0 + lam 2 + lam 4,
      lam 1 + lam 3 + lam 5] := by
  funext j
  fin_cases j <;> simp [E5, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-! ## The flux cone -/

theorem N5_ker_iff (v : Fin 5 → ℝ) :
    N5.stoich.mulVec v = 0 ↔ v 0 + v 1 + v 2 = v 3 + v 4 := by
  rw [N5_stoich_eq]
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Fin.sum_univ_five] at h0
    linarith
  · intro h
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Fin.sum_univ_five] <;> linarith

/-- Coefficients of a flux `v` with `v 0 + v 1 + v 2 = v 3 + v 4 = S` on the columns of `E5`. -/
def genLam (v : Fin 5 → ℝ) (S : ℝ) : Fin 6 → ℝ :=
  ![S⁻¹ * (v 0 * v 3), S⁻¹ * (v 0 * v 4), S⁻¹ * (v 1 * v 3), S⁻¹ * (v 1 * v 4),
    S⁻¹ * (v 2 * v 3), S⁻¹ * (v 2 * v 4)]

theorem E5_genLam (v : Fin 5 → ℝ) (S : ℝ) (hS0 : S ≠ 0) (h3 : v 0 + v 1 + v 2 = S)
    (h4 : v 3 + v 4 = S) : E5.mulVec (genLam v S) = v := by
  have h : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0
  rw [E5_mulVec]
  funext j
  fin_cases j
  · show S⁻¹ * (v 0 * v 3) + S⁻¹ * (v 0 * v 4) = v 0
    linear_combination (v 0) * h + (v 0 * S⁻¹) * h4
  · show S⁻¹ * (v 1 * v 3) + S⁻¹ * (v 1 * v 4) = v 1
    linear_combination (v 1) * h + (v 1 * S⁻¹) * h4
  · show S⁻¹ * (v 2 * v 3) + S⁻¹ * (v 2 * v 4) = v 2
    linear_combination (v 2) * h + (v 2 * S⁻¹) * h4
  · show S⁻¹ * (v 0 * v 3) + S⁻¹ * (v 1 * v 3) + S⁻¹ * (v 2 * v 3) = v 3
    linear_combination (v 3) * h + (v 3 * S⁻¹) * h3
  · show S⁻¹ * (v 0 * v 4) + S⁻¹ * (v 1 * v 4) + S⁻¹ * (v 2 * v 4) = v 4
    linear_combination (v 4) * h + (v 4 * S⁻¹) * h3

/-- The columns of `E5` generate the flux cone, and positive fluxes have positive
coefficients. -/
theorem E5_generates (v : Fin 5 → ℝ) (hv : ∀ j, 0 ≤ v j) (hN : N5.stoich.mulVec v = 0) :
    (∃ lam : Fin 6 → ℝ, (∀ k, 0 ≤ lam k) ∧ E5.mulVec lam = v) ∧
    ((∀ j, 0 < v j) → ∃ lam : Fin 6 → ℝ, (∀ k, 0 < lam k) ∧ E5.mulVec lam = v) := by
  have hk := (N5_ker_iff v).mp hN
  refine ⟨?_, ?_⟩
  · by_cases hS0 : v 0 + v 1 + v 2 = 0
    · refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
      have z0 : v 0 = 0 := by linarith [hv 0, hv 1, hv 2]
      have z1 : v 1 = 0 := by linarith [hv 0, hv 1, hv 2]
      have z2 : v 2 = 0 := by linarith [hv 0, hv 1, hv 2]
      have z3 : v 3 = 0 := by linarith [hv 3, hv 4]
      have z4 : v 4 = 0 := by linarith [hv 3, hv 4]
      rw [E5_mulVec]
      funext j
      fin_cases j
      · show (0 : ℝ) + 0 = v 0
        linarith
      · show (0 : ℝ) + 0 = v 1
        linarith
      · show (0 : ℝ) + 0 = v 2
        linarith
      · show (0 : ℝ) + 0 + 0 = v 3
        linarith
      · show (0 : ℝ) + 0 + 0 = v 4
        linarith
    · have hSpos : 0 < v 0 + v 1 + v 2 :=
        lt_of_le_of_ne (by linarith [hv 0, hv 1, hv 2]) (Ne.symm hS0)
      refine ⟨genLam v (v 0 + v 1 + v 2), ?_, E5_genLam v _ hS0 rfl hk.symm⟩
      intro k
      fin_cases k <;>
        exact mul_nonneg (inv_nonneg.mpr hSpos.le) (mul_nonneg (hv _) (hv _))
  · intro hp
    have hSpos : 0 < v 0 + v 1 + v 2 := by linarith [hp 0, hp 1, hp 2]
    refine ⟨genLam v (v 0 + v 1 + v 2), ?_, E5_genLam v _ hSpos.ne' rfl hk.symm⟩
    intro k
    fin_cases k <;> exact mul_pos (inv_pos.mpr hSpos) (mul_pos (hp _) (hp _))

/-- Each column of `E5` spans an extreme ray of the flux cone. -/
theorem E5_extreme (k : Fin 6) (u w : Fin 5 → ℝ) (hu : ∀ j, 0 ≤ u j) (hw : ∀ j, 0 ≤ w j)
    (hNu : N5.stoich.mulVec u = 0) (huw : ∀ j, u j + w j = E5 j k) : ∃ t : ℝ, ∀ j, u j = t * E5 j k := by
  have hk := (N5_ker_iff u).mp hNu
  refine ⟨u 0 + u 1 + u 2, ?_⟩
  have h0 := huw 0
  have h1 := huw 1
  have h2 := huw 2
  have h3 := huw 3
  have h4 := huw 4
  fin_cases k <;> simp [E5] at h0 h1 h2 h3 h4 <;> intro j <;> fin_cases j <;> simp [E5] <;>
    linarith [hu 0, hu 1, hu 2, hu 3, hu 4, hw 0, hw 1, hw 2, hw 3, hw 4]

theorem crit5_eq (h : Fin 3 → ℝ) (lam : Fin 6 → ℝ) :
    crit5 h lam = ∑ k, ∑ i, (critCoeff k i : ℝ) * lam k * h i := by
  unfold crit5
  rw [E5_mulVec, Matrix.det_fin_three]
  simp [Network.jac, Network.stoich, N5, W5, critCoeff, Matrix.mul_apply,
    Matrix.diagonal_apply, Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_six]
  ring

theorem N5_strict_separating_hyperplane :
    (∀ k i, 0 < critCoeff k i → sepLam k + sepH i ≤ 0) ∧
    (∀ k i, critCoeff k i < 0 → 0 ≤ sepLam k + sepH i) ∧
    (∃ k i, critCoeff k i < 0 ∧ 0 < sepLam k + sepH i) := by decide

theorem crit5_expand (h : Fin 3 → ℝ) (lam : Fin 6 → ℝ) :
    crit5 h lam = lam 0 * (-h 0 + 5 * h 2) + lam 1 * (-h 0 + 6 * h 1)
      + lam 2 * (-2 * h 1 + 3 * h 2) + lam 3 * (4 * h 1 - 2 * h 2)
      + lam 4 * (h 0 + 6 * h 2) + lam 5 * (h 0 + 6 * h 1 + h 2) := by
  rw [crit5_eq]
  simp [Fin.sum_univ_six, Fin.sum_univ_three, critCoeff]
  ring

/-- Closure property: the nonpositive locus of the critical polynomial in the positive
orthant is contained in the closure of the negative locus. -/
theorem N5_closure_property (h : Fin 3 → ℝ) (lam : Fin 6 → ℝ) (hh : ∀ i, 0 < h i)
    (hl : ∀ k, 0 < lam k) (hq : crit5 h lam ≤ 0) :
    (h, lam) ∈ closure {z : (Fin 3 → ℝ) × (Fin 6 → ℝ) |
      (∀ i, 0 < z.1 i) ∧ (∀ k, 0 < z.2 k) ∧ crit5 z.1 z.2 < 0} := by
  let f : ℝ → (Fin 3 → ℝ) × (Fin 6 → ℝ) := fun ε => (h, Function.update lam 4 (lam 4 - ε))
  have hf : Continuous f :=
    continuous_const.prodMk (continuous_const.update 4 (continuous_const.sub continuous_id))
  have h0 : f 0 = (h, lam) := by simp [f]
  apply mem_closure_of_frequently_of_tendsto (b := nhdsWithin 0 (Ioi 0)) (f := f)
  · apply Filter.Eventually.frequently
    have hmem : Ioo (0 : ℝ) (lam 4) ∈ nhdsWithin (0 : ℝ) (Ioi 0) := Ioo_mem_nhdsGT (hl 4)
    filter_upwards [hmem] with ε hε
    refine ⟨hh, ?_, ?_⟩
    · intro k
      by_cases hk : k = 4
      · subst hk; simp [f]; exact hε.2
      · simp [f, Function.update_of_ne hk]; exact hl k
    · rw [crit5_expand] at hq ⊢
      have e0 : (f ε).2 0 = lam 0 := by simp [f, Function.update_apply]
      have e1 : (f ε).2 1 = lam 1 := by simp [f, Function.update_apply]
      have e2 : (f ε).2 2 = lam 2 := by simp [f, Function.update_apply]
      have e3 : (f ε).2 3 = lam 3 := by simp [f, Function.update_apply]
      have e4 : (f ε).2 4 = lam 4 - ε := by simp [f]
      have e5 : (f ε).2 5 = lam 5 := by simp [f, Function.update_apply]
      rw [e0, e1, e2, e3, e4, e5]
      have : (f ε).1 = h := rfl
      rw [this]
      nlinarith [mul_pos hε.1 (hh 0), mul_pos hε.1 (hh 2)]
  · rw [← h0]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem N5_Omega_nonempty : (N5.Omega W5).Nonempty := ⟨_, mem_v1⟩

end TelekFeliuProof
