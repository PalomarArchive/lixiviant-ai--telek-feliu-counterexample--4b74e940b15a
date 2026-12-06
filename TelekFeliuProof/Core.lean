module

public import Mathlib

/-!
Real algebra and calculus: the key polynomial inequality, the single-crossing lemma
for `Np` and the sign-monotonicity lemma for `Hp`.
-/

@[expose] public section

open Set

noncomputable section

namespace TelekFeliuProof

/-- The third coordinate along a compatibility segment. -/
def Yc (T d x : ℝ) : ℝ := d + T / 2 * (1 - x)

def Np (a b c e T d x : ℝ) : ℝ :=
  2 * e * (a * (T * (1 - x) / 2) * (T * x) ^ 3 + b * (T * x) ^ 2 * Yc T d x ^ 2)
    - b * T ^ 2 * d ^ 2 * (c * (T * x) ^ 3 * Yc T d x ^ 5 + e)

def Hp (b o c e T d x : ℝ) : ℝ :=
  2 * e * o * (T * x) ^ 3
    - (2 * e - b * T ^ 2 * d ^ 2) * (T * (1 - x) / 2) * Yc T d x
      * (c * (T * x) ^ 3 * Yc T d x ^ 5 + e)

/-- The scalar steady-state polynomial. -/
def Fs (a b o c e K X Y : ℝ) : ℝ :=
  a * K ^ 2 * X ^ 3 * Y + b * K * X ^ 2 * Y ^ 3 + o * X ^ 3 - c * K * X ^ 3 * Y ^ 6 - e * K * Y

theorem Fs_split (a b o c e T d x : ℝ) :
    2 * e * Fs a b o c e (T * (1 - x) / 2) (T * x) (Yc T d x)
      = (T * (1 - x) / 2) * Yc T d x * Np a b c e T d x + Hp b o c e T d x := by
  unfold Fs Np Hp; ring

theorem key_pos {x Y d : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hd : 0 < d) (hY : d < Y) :
    0 < 4 * x ^ 4 * Y ^ 5 - 5 * d * x ^ 4 * Y ^ 4 - 2 * d ^ 3 * x ^ 2 * Y ^ 2
      + 4 * d ^ 4 * x ^ 3 * Y + 3 * d ^ 5 - 4 * d ^ 5 * x := by
  have hu : 0 < 1 - x := by linarith
  have ht : 0 < Y - d := by linarith
  have id : 4 * x ^ 4 * Y ^ 5 - 5 * d * x ^ 4 * Y ^ 4 - 2 * d ^ 3 * x ^ 2 * Y ^ 2
      + 4 * d ^ 4 * x ^ 3 * Y + 3 * d ^ 5 - 4 * d ^ 5 * x
      = d ^ 3 * x ^ 2 * ((2 * (1 - x) * d - x * (Y - d)) ^ 2 + 7 * (x * (Y - d)) ^ 2)
        + d ^ 2 * x * (4 * ((1 - x) * d + x * (Y - d)) * ((1 - x) * d - x * (Y - d)) ^ 2
            + 4 * (1 - x) ^ 3 * d ^ 3 + 16 * (x * (Y - d)) ^ 3)
        + d * (2 * (1 - x) ^ 4 * d ^ 4 + ((1 - x) ^ 2 * d ^ 2 - (x * (Y - d)) ^ 2) ^ 2
            + 14 * (x * (Y - d)) ^ 4)
        + 4 * x ^ 4 * (Y - d) ^ 5 := by ring
  rw [id]
  generalize 1 - x = u at hu ⊢
  generalize Y - d = t at ht ⊢
  positivity

def G (T d x : ℝ) : ℝ := x ^ 3 * Yc T d x ^ 5 - 2 * d ^ 3 * x ^ 2 * Yc T d x ^ 2 + d ^ 5

def G' (T d x : ℝ) : ℝ :=
  3 * x ^ 2 * Yc T d x ^ 5 + x ^ 3 * (5 * Yc T d x ^ 4 * (-(T / 2)))
    - (2 * d ^ 3 * (2 * x) * Yc T d x ^ 2 + 2 * d ^ 3 * x ^ 2 * (2 * Yc T d x * (-(T / 2))))

theorem hasDerivAt_Yc (T d x : ℝ) : HasDerivAt (Yc T d) (-(T / 2)) x := by
  have h := (((hasDerivAt_id' x).const_sub 1).const_mul (T / 2)).const_add d
  have e : -(T / 2) = T / 2 * -1 := by ring
  rw [e]
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  unfold Yc
  ring

theorem hasDerivAt_G (T d x : ℝ) : HasDerivAt (G T d) (G' T d x) x := by
  have hY := hasDerivAt_Yc T d x
  have h := ((((hasDerivAt_pow 3 x).mul (hY.pow 5)).sub
    (((hasDerivAt_pow 2 x).const_mul (2 * d ^ 3)).mul (hY.pow 2))).add_const (d ^ 5))
  have hG := h.congr_of_eventuallyEq (f₁ := G T d)
    (Filter.Eventually.of_forall fun y => by unfold G; rfl)
  convert hG using 1
  unfold G'
  simp only [Pi.pow_apply]
  norm_num

/-- The ratio `G / ((1 - x) x³)` is strictly decreasing on `(0,1)`. -/
theorem G_ratio_anti {T d : ℝ} (hT : 0 < T) (hd : 0 < d) {x1 x2 : ℝ}
    (h1 : 0 < x1) (h12 : x1 < x2) (h2 : x2 < 1) :
    G T d x2 * ((1 - x1) * x1 ^ 3) < G T d x1 * ((1 - x2) * x2 ^ 3) := by
  let ψ : ℝ → ℝ := fun x => G T d x / ((1 - x) * x ^ 3)
  have hD : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < (1 - x) * x ^ 3 := fun x hx =>
    mul_pos (by linarith [hx.2]) (pow_pos hx.1 3)
  have hder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ
      ((G' T d x * ((1 - x) * x ^ 3) - G T d x * ((-1) * x ^ 3 + (1 - x) * (3 * x ^ 2)))
        / ((1 - x) * x ^ 3) ^ 2) x := by
    intro x hx
    have hden : HasDerivAt (fun x : ℝ => (1 - x) * x ^ 3)
        ((-1) * x ^ 3 + (1 - x) * (3 * x ^ 2)) x := by
      have h := ((hasDerivAt_id' x).const_sub 1).mul (hasDerivAt_pow 3 x)
      convert h using 1
    exact (hasDerivAt_G T d x).div hden (hD x hx).ne'
  have anti : StrictAntiOn ψ (Ioo 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    · intro x hx
      exact (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hder x hx).deriv]
      apply div_neg_of_neg_of_pos _ (pow_pos (hD x hx) 2)
      have hY : d < Yc T d x := by
        unfold Yc
        have : 0 < T / 2 * (1 - x) := mul_pos (by linarith) (by linarith [hx.2])
        linarith
      have key := key_pos hx.1 hx.2 hd hY
      have id : G' T d x * ((1 - x) * x ^ 3) - G T d x * ((-1) * x ^ 3 + (1 - x) * (3 * x ^ 2))
          = -(x ^ 2 * (4 * x ^ 4 * Yc T d x ^ 5 - 5 * d * x ^ 4 * Yc T d x ^ 4
            - 2 * d ^ 3 * x ^ 2 * Yc T d x ^ 2 + 4 * d ^ 4 * x ^ 3 * Yc T d x
            + 3 * d ^ 5 - 4 * d ^ 5 * x)) := by
        unfold G G' Yc; ring
      rw [id]
      exact neg_neg_of_pos (mul_pos (pow_pos hx.1 2) key)
  have hx1 : x1 ∈ Ioo (0 : ℝ) 1 := ⟨h1, by linarith⟩
  have hx2 : x2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, h2⟩
  have h := anti hx1 hx2 h12
  simp only [ψ] at h
  rw [div_lt_div_iff₀ (hD x2 hx2) (hD x1 hx1)] at h
  exact h

theorem Np_wall (a b c T d x : ℝ) :
    Np a b c (c * T ^ 3 * d ^ 5) T d x
      = c * T ^ 5 * d ^ 2 * (a * T ^ 2 * d ^ 3 * ((1 - x) * x ^ 3) - b * G T d x) := by
  unfold Np G Yc; ring

theorem Np_zero (a b c e T d : ℝ) : Np a b c e T d 0 = -(b * T ^ 2 * d ^ 2 * e) := by
  unfold Np; ring

theorem Np_one_wall (a b c T d : ℝ) : Np a b c (c * T ^ 3 * d ^ 5) T d 1 = 0 := by
  unfold Np Yc; ring

/-- Single crossing of `Np` on the wall. -/
theorem Ncross {a b c T d x1 x2 : ℝ} (hb : 0 < b) (hc : 0 < c) (hT : 0 < T) (hd : 0 < d)
    (h1 : 0 < x1) (h12 : x1 < x2) (h2 : x2 < 1)
    (h : 0 ≤ Np a b c (c * T ^ 3 * d ^ 5) T d x1) :
    0 < Np a b c (c * T ^ 3 * d ^ 5) T d x2 := by
  rw [Np_wall] at h ⊢
  have hpos : 0 < c * T ^ 5 * d ^ 2 := by positivity
  have hA : 0 ≤ a * T ^ 2 * d ^ 3 * ((1 - x1) * x1 ^ 3) - b * G T d x1 :=
    nonneg_of_mul_nonneg_right h hpos
  apply mul_pos hpos
  have anti := G_ratio_anti hT hd h1 h12 h2
  have hD1 : 0 < (1 - x1) * x1 ^ 3 := mul_pos (by linarith) (pow_pos h1 3)
  have hD2 : 0 < (1 - x2) * x2 ^ 3 := mul_pos (by linarith) (pow_pos (by linarith) 3)
  have s1 : b * (G T d x2 * ((1 - x1) * x1 ^ 3)) < b * (G T d x1 * ((1 - x2) * x2 ^ 3)) :=
    mul_lt_mul_of_pos_left anti hb
  have s2 := mul_nonneg hA hD2.le
  have s3 : 0 < (a * T ^ 2 * d ^ 3 * ((1 - x2) * x2 ^ 3) - b * G T d x2) * ((1 - x1) * x1 ^ 3) := by
    nlinarith
  exact pos_of_mul_pos_left s3 hD1.le

/-- Sign monotonicity of `Hp`. -/
theorem Hmono {b o c e T d x1 x2 : ℝ} (ho : 0 < o) (hc : 0 < c) (he : 0 < e)
    (hT : 0 < T) (hd : 0 < d) (h1 : 0 ≤ x1) (h12 : x1 < x2) (h2 : x2 ≤ 1)
    (h : 0 ≤ Hp b o c e T d x1) : 0 < Hp b o c e T d x2 := by
  have hx2 : 0 < x2 := by linarith
  have hK2 : 0 ≤ T * (1 - x2) / 2 := by
    have : 0 ≤ T * (1 - x2) := mul_nonneg hT.le (by linarith)
    linarith
  have hK12 : T * (1 - x2) / 2 < T * (1 - x1) / 2 := by nlinarith
  have hY2 : 0 < Yc T d x2 := by
    unfold Yc
    have : 0 ≤ T / 2 * (1 - x2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hY12 : Yc T d x2 < Yc T d x1 := by unfold Yc; nlinarith
  have hfst : 0 < 2 * e * o * (T * x2) ^ 3 := by positivity
  by_cases hc0 : 2 * e - b * T ^ 2 * d ^ 2 ≤ 0
  · unfold Hp
    have hQ : 0 ≤ T * (1 - x2) / 2 * Yc T d x2 * (c * (T * x2) ^ 3 * Yc T d x2 ^ 5 + e) := by
      positivity
    nlinarith [mul_nonneg (neg_nonneg.mpr hc0) hQ]
  · rw [not_le] at hc0
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exfalso
      have hY0 : 0 < Yc T d 0 := lt_trans hY2 hY12
      have : Hp b o c e T d 0
          = -((2 * e - b * T ^ 2 * d ^ 2) * (T / 2 * Yc T d 0 * e)) := by unfold Hp; ring
      rw [this] at h
      have : 0 < (2 * e - b * T ^ 2 * d ^ 2) * (T / 2 * Yc T d 0 * e) := by positivity
      linarith
    · have hx13 : x1 ^ 3 < x2 ^ 3 := pow_lt_pow_left₀ h12 h1'.le (by norm_num)
      have hY5 : Yc T d x2 ^ 5 < Yc T d x1 ^ 5 := pow_lt_pow_left₀ hY12 hY2.le (by norm_num)
      have hB : c * T ^ 3 * x1 ^ 3 * x2 ^ 3 * Yc T d x2 ^ 5 + e * x1 ^ 3
          < c * T ^ 3 * x1 ^ 3 * x2 ^ 3 * Yc T d x1 ^ 5 + e * x2 ^ 3 := by
        have hp : 0 < c * T ^ 3 * x1 ^ 3 * x2 ^ 3 := by positivity
        nlinarith [mul_lt_mul_of_pos_left hY5 hp, mul_lt_mul_of_pos_left hx13 he]
      have hB0 : 0 ≤ c * T ^ 3 * x1 ^ 3 * x2 ^ 3 * Yc T d x2 ^ 5 + e * x1 ^ 3 := by positivity
      have hKY : T * (1 - x2) / 2 * Yc T d x2 < T * (1 - x1) / 2 * Yc T d x1 :=
        mul_lt_mul'' hK12 hY12 hK2 hY2.le
      have hQ := mul_lt_mul'' hKY hB (mul_nonneg hK2 hY2.le) hB0
      have hQ' := mul_lt_mul_of_pos_left hQ hc0
      have e1 : Hp b o c e T d x1 * x2 ^ 3 = 2 * e * o * T ^ 3 * x1 ^ 3 * x2 ^ 3
          - (2 * e - b * T ^ 2 * d ^ 2) * (T * (1 - x1) / 2 * Yc T d x1
            * (c * T ^ 3 * x1 ^ 3 * x2 ^ 3 * Yc T d x1 ^ 5 + e * x2 ^ 3)) := by
        unfold Hp; ring
      have e2 : Hp b o c e T d x2 * x1 ^ 3 = 2 * e * o * T ^ 3 * x1 ^ 3 * x2 ^ 3
          - (2 * e - b * T ^ 2 * d ^ 2) * (T * (1 - x2) / 2 * Yc T d x2
            * (c * T ^ 3 * x1 ^ 3 * x2 ^ 3 * Yc T d x2 ^ 5 + e * x1 ^ 3)) := by
        unfold Hp; ring
      have s1 : 0 ≤ Hp b o c e T d x1 * x2 ^ 3 := mul_nonneg h (pow_pos hx2 3).le
      have s2 : 0 < Hp b o c e T d x2 * x1 ^ 3 := by linarith
      exact pos_of_mul_pos_left s2 (pow_pos h1' 3).le

/-- On the wall the two sign patterns exclude one another. -/
theorem wall_excl {a b o c T d x y : ℝ} (hb : 0 < b) (ho : 0 < o) (hc : 0 < c)
    (hT : 0 < T) (hd : 0 < d) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hNx : 0 < Np a b c (c * T ^ 3 * d ^ 5) T d x)
    (hHx : Hp b o c (c * T ^ 3 * d ^ 5) T d x < 0)
    (hNy : Np a b c (c * T ^ 3 * d ^ 5) T d y < 0)
    (hHy : 0 < Hp b o c (c * T ^ 3 * d ^ 5) T d y) : False := by
  have he : 0 < c * T ^ 3 * d ^ 5 := by positivity
  have hx0 : 0 < x := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, Np_zero] at hNx
      have : 0 < b * T ^ 2 * d ^ 2 * (c * T ^ 3 * d ^ 5) := by positivity
      linarith
    · exact h
  rcases lt_trichotomy y x with h | h | h
  · linarith [Hmono ho hc he hT hd hy.1 h hx.2 hHy.le]
  · rw [h] at hNy; linarith
  · rcases eq_or_lt_of_le hy.2 with h1 | h1
    · rw [h1, Np_one_wall] at hNy; exact lt_irrefl _ hNy
    · linarith [Ncross (a := a) hb hc hT hd hx0 h h1 hNx.le]

/-- Two roots on the wall force one of the two sign patterns. -/
theorem wall_some {a b o c T d x1 x2 : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hT : 0 < T) (hd : 0 < d) (h1 : 0 < x1) (h12 : x1 < x2) (h2 : x2 < 1)
    (hF1 : Fs a b o c (c * T ^ 3 * d ^ 5) (T * (1 - x1) / 2) (T * x1) (Yc T d x1) = 0)
    (hF2 : Fs a b o c (c * T ^ 3 * d ^ 5) (T * (1 - x2) / 2) (T * x2) (Yc T d x2) = 0) :
    (∃ x ∈ Icc (0 : ℝ) 1, 0 < Np a b c (c * T ^ 3 * d ^ 5) T d x ∧
        Hp b o c (c * T ^ 3 * d ^ 5) T d x < 0) ∨
    (∃ x ∈ Icc (0 : ℝ) 1, Np a b c (c * T ^ 3 * d ^ 5) T d x < 0 ∧
        0 < Hp b o c (c * T ^ 3 * d ^ 5) T d x) := by
  have s1 := Fs_split a b o c (c * T ^ 3 * d ^ 5) T d x1
  have s2 := Fs_split a b o c (c * T ^ 3 * d ^ 5) T d x2
  rw [hF1, mul_zero] at s1
  rw [hF2, mul_zero] at s2
  have pos : ∀ x : ℝ, 0 < x → x < 1 → 0 < T * (1 - x) / 2 * Yc T d x := by
    intro x _ hx1
    have hK : 0 < T * (1 - x) / 2 := by
      have : 0 < T * (1 - x) := mul_pos hT (by linarith)
      linarith
    have hY : 0 < Yc T d x := by
      unfold Yc
      have : 0 < T / 2 * (1 - x) := mul_pos (by linarith) (by linarith)
      linarith
    exact mul_pos hK hY
  rcases le_or_gt 0 (Np a b c (c * T ^ 3 * d ^ 5) T d x1) with h | h
  · left
    have hN2 := Ncross (a := a) hb hc hT hd h1 h12 h2 h
    refine ⟨x2, ⟨by linarith, h2.le⟩, hN2, ?_⟩
    have := mul_pos (pos x2 (by linarith) h2) hN2
    linarith
  · right
    refine ⟨x1, ⟨h1.le, by linarith⟩, h, ?_⟩
    have := mul_pos_of_neg_of_neg (neg_neg_of_pos (pos x1 h1 (by linarith))) h
    nlinarith

end TelekFeliuProof
