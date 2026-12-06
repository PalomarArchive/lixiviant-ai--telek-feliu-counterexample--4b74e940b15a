module

public import Mathlib

/-!
A winding obstruction to contractibility, via the covering map `exp : ℂ → ℂ \ {0}`.
-/

@[expose] public section

open scoped unitInterval

noncomputable section

namespace TelekFeliuProof

/-- Winding obstruction: a nowhere-vanishing complex observable which crosses the real
axis on its positive side along one path and on its negative side along another path
with the same endpoints obstructs contractibility. -/
theorem slit_obstruction {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0)
    {a b : X} (c d : Path a b) (ha : 0 < (f a).im) (hb : (f b).im < 0)
    (hc : ∀ t, f (c t) ∈ Complex.slitPlane) (hd : ∀ t, -f (d t) ∈ Complex.slitPlane) :
    ¬ ContractibleSpace X := by
  intro hX
  have cov := Complex.isCoveringMap_exp
  let fP : C(X, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, hf x⟩, by fun_prop⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic c d
  have hrel : (fP.comp c.toContinuousMap).HomotopicRel (fP.comp d.toContinuousMap) {0, 1} :=
    ⟨H.compContinuousMap fP⟩
  let Lc : C(I, ℂ) := ⟨fun t => Complex.log (f (c t)),
    Continuous.clog (f.continuous.comp c.continuous) hc⟩
  let Ld : C(I, ℂ) := ⟨fun t => Complex.log (-f (d t)) + Real.pi * Complex.I,
    (Continuous.clog (f.continuous.comp d.continuous).neg hd).add continuous_const⟩
  have h0 : Ld 0 = Lc 0 := by
    apply Complex.ext
    · simp [Lc, Ld, Complex.log_re]
    · simp [Lc, Ld, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos ha]
  have e₀ : (fP.comp c.toContinuousMap) 0 = ⟨_, (Lc 0).exp_ne_zero⟩ := by
    apply Subtype.ext
    simp [fP, Lc, Complex.exp_log (hf a)]
  have e₁ : (fP.comp d.toContinuousMap) 0 = ⟨_, (Lc 0).exp_ne_zero⟩ := by
    apply Subtype.ext
    simp [fP, Lc, Complex.exp_log (hf a)]
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel (Lc 0) e₀ e₁
  have hLc : Lc = cov.liftPath (fP.comp c.toContinuousMap) (Lc 0) e₀ := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, rfl⟩
    funext t
    apply Subtype.ext
    simp [fP, Lc, Complex.exp_log (hf _)]
  have hLd : Ld = cov.liftPath (fP.comp d.toContinuousMap) (Lc 0) e₁ := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, h0⟩
    funext t
    apply Subtype.ext
    have hne : -f (d t) ≠ 0 := neg_ne_zero.mpr (hf _)
    simp [fP, Ld, Complex.exp_add, Complex.exp_log hne]
  rw [← hLc, ← hLd] at key
  have him := congrArg Complex.im key
  simp [Lc, Ld, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hb] at him
  linarith [Real.pi_pos]

end TelekFeliuProof
