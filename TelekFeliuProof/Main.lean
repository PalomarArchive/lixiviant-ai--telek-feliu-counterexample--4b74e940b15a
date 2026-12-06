module

public import Mathlib
public import TelekFeliuProof.Defs
public import TelekFeliuProof.Slit
public import TelekFeliuProof.Core

/-!
Reduction of steady states of `N5` to a scalar polynomial, the two observables,
the explicit loop, and the proof that the multistationarity region is not contractible.
-/

@[expose] public section

open Set
open scoped unitInterval

noncomputable section

namespace TelekFeliuProof

open TelekFeliu

/-! ## Reduction to the scalar polynomial -/

abbrev P := (Fin 5 → ℝ) × (Fin 2 → ℝ)

theorem steady_iff (κ : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    N5.IsSteadyState κ x ↔ Fs (κ 0) (κ 1) (κ 2) (κ 3) (κ 4) (x 0) (x 1) (x 2) = 0 := by
  unfold Network.IsSteadyState
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [Network.stoich, Network.rate, N5, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Fin.prod_univ_three] at h0
    unfold Fs
    linarith
  · intro h
    unfold Fs at h
    funext i
    fin_cases i <;>
      simp [Network.stoich, Network.rate, N5, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        Fin.prod_univ_three] <;> linarith

theorem W5_iff (x : Fin 3 → ℝ) (c : Fin 2 → ℝ) :
    W5.mulVec x = c ↔ x 0 - x 2 = c 0 ∧ x 1 + 2 * x 2 = c 1 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [W5, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

def Tp (p : P) : ℝ := p.2 1 + 2 * p.2 0
def dp (p : P) : ℝ := -p.2 0

def FsP (p : P) (x : ℝ) : ℝ :=
  Fs (p.1 0) (p.1 1) (p.1 2) (p.1 3) (p.1 4) (Tp p * (1 - x) / 2) (Tp p * x) (Yc (Tp p) (dp p) x)
def NpP (p : P) (x : ℝ) : ℝ := Np (p.1 0) (p.1 1) (p.1 3) (p.1 4) (Tp p) (dp p) x
def HpP (p : P) (x : ℝ) : ℝ := Hp (p.1 1) (p.1 2) (p.1 3) (p.1 4) (Tp p) (dp p) x

theorem coords (p : P) (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) (hW : W5.mulVec x = p.2) :
    0 < Tp p ∧ 0 < x 1 / Tp p ∧ x 1 / Tp p < 1 ∧ Tp p * (1 - x 1 / Tp p) / 2 = x 0 ∧
      Tp p * (x 1 / Tp p) = x 1 ∧ Yc (Tp p) (dp p) (x 1 / Tp p) = x 2 := by
  obtain ⟨h0, h1⟩ := (W5_iff x p.2).mp hW
  have hT : Tp p = x 1 + 2 * x 0 := by unfold Tp; linarith
  have hTpos : 0 < Tp p := by rw [hT]; linarith [hx 0, hx 1]
  have hd : dp p = x 2 - x 0 := by unfold dp; linarith
  refine ⟨hTpos, div_pos (hx 1) hTpos, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_one hTpos, hT]; linarith [hx 0]
  · field_simp; rw [hT]; ring
  · field_simp
  · unfold Yc; rw [hd]; field_simp; rw [hT]; ring

theorem roots_of_mem {p : P} (hp : p ∈ N5.Omega W5) :
    (∀ j, 0 < p.1 j) ∧ 0 < Tp p ∧ ∃ x1 x2 : ℝ, 0 < x1 ∧ x1 < x2 ∧ x2 < 1 ∧
      FsP p x1 = 0 ∧ FsP p x2 = 0 := by
  obtain ⟨hκ, x, y, hxy, hx, hy, hWx, hWy, hSx, hSy⟩ := hp
  obtain ⟨hT, ax0, ax1, aK, aX, aY⟩ := coords p x hx hWx
  obtain ⟨-, bx0, bx1, bK, bX, bY⟩ := coords p y hy hWy
  refine ⟨hκ, hT, ?_⟩
  have rx : FsP p (x 1 / Tp p) = 0 := by
    unfold FsP; rw [aK, aX, aY]; exact (steady_iff p.1 x).mp hSx
  have ry : FsP p (y 1 / Tp p) = 0 := by
    unfold FsP; rw [bK, bX, bY]; exact (steady_iff p.1 y).mp hSy
  have hne : x 1 / Tp p ≠ y 1 / Tp p := by
    intro he
    apply hxy
    funext i
    fin_cases i
    · show x 0 = y 0; rw [← aK, ← bK, he]
    · show x 1 = y 1; rw [← aX, ← bX, he]
    · show x 2 = y 2; rw [← aY, ← bY, he]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, _, ax0, h, bx1, rx, ry⟩
  · exact ⟨_, _, bx0, h, ax1, ry, rx⟩

/-! ## The two observables -/

/-- Supremum over `[0,1]` of the positive part of `min N H`. -/
def S (N H : ℝ → ℝ) : ℝ := sSup ((fun x => max 0 (min (N x) (H x))) '' Icc (0 : ℝ) 1)

theorem S_pos {N H : ℝ → ℝ} (hN : Continuous N) (hH : Continuous H) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (h1 : 0 < N x) (h2 : 0 < H x) : 0 < S N H := by
  have hc : Continuous fun x => max 0 (min (N x) (H x)) := by fun_prop
  have hb : BddAbove ((fun x => max 0 (min (N x) (H x))) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hc).bddAbove
  have hle : max 0 (min (N x) (H x)) ≤ S N H := le_csSup hb ⟨x, hx, rfl⟩
  have : 0 < max 0 (min (N x) (H x)) := lt_max_of_lt_right (lt_min h1 h2)
  linarith

theorem S_zero {N H : ℝ → ℝ} (h : ∀ x ∈ Icc (0 : ℝ) 1, ¬(0 < N x ∧ 0 < H x)) : S N H = 0 := by
  have hv : ∀ x ∈ Icc (0 : ℝ) 1, max 0 (min (N x) (H x)) = 0 := by
    intro x hx
    apply max_eq_left
    by_contra hcon
    rw [not_le] at hcon
    exact h x hx (lt_min_iff.mp hcon)
  have : (fun x => max 0 (min (N x) (H x))) '' Icc (0 : ℝ) 1 = {0} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hv x hx
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, hv 0 ⟨le_rfl, zero_le_one⟩⟩
  unfold S
  rw [this, csSup_singleton]

theorem continuous_S {N H : P → ℝ → ℝ} (hN : Continuous fun q : P × ℝ => N q.1 q.2)
    (hH : Continuous fun q : P × ℝ => H q.1 q.2) : Continuous fun p => S (N p) (H p) := by
  unfold S
  exact isCompact_Icc.continuous_sSup (f := fun p x => max 0 (min (N p x) (H p x)))
    (by
      show Continuous fun q : P × ℝ => max 0 (min (N q.1 q.2) (H q.1 q.2))
      fun_prop)

theorem continuous_NpP : Continuous fun q : P × ℝ => NpP q.1 q.2 := by
  unfold NpP Np Yc Tp dp; fun_prop

theorem continuous_HpP : Continuous fun q : P × ℝ => HpP q.1 q.2 := by
  unfold HpP Hp Yc Tp dp; fun_prop

theorem continuous_NpP_x (p : P) : Continuous (NpP p) := by
  unfold NpP Np Yc; fun_prop

theorem continuous_HpP_x (p : P) : Continuous (HpP p) := by
  unfold HpP Hp Yc; fun_prop

def pi1 (p : P) : ℝ := S (NpP p) (fun x => -HpP p x) - S (fun x => -NpP p x) (HpP p)
def pi2 (p : P) : ℝ := p.1 3 * Tp p ^ 3 * dp p ^ 5 - p.1 4

theorem continuous_pi1 : Continuous pi1 := by
  unfold pi1
  exact (continuous_S continuous_NpP continuous_HpP.neg).sub
    (continuous_S continuous_NpP.neg continuous_HpP)

theorem continuous_pi2 : Continuous pi2 := by
  unfold pi2 Tp dp; fun_prop

theorem wall_data {p : P} (hκ : ∀ j, 0 < p.1 j) (hT : 0 < Tp p) (hw : pi2 p = 0) :
    p.1 4 = p.1 3 * Tp p ^ 3 * dp p ^ 5 ∧ 0 < dp p := by
  unfold pi2 at hw
  have he : p.1 4 = p.1 3 * Tp p ^ 3 * dp p ^ 5 := by linarith
  refine ⟨he, ?_⟩
  by_contra hd
  rw [not_lt] at hd
  have h5 : dp p ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hd
  have hpos : 0 < p.1 3 * Tp p ^ 3 := mul_pos (hκ 3) (pow_pos hT 3)
  have := hκ 4
  nlinarith

theorem pi1_pos {p : P} (hκ : ∀ j, 0 < p.1 j) (hT : 0 < Tp p) (hw : pi2 p = 0) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hN : 0 < NpP p x) (hH : HpP p x < 0) : 0 < pi1 p := by
  obtain ⟨he, hd⟩ := wall_data hκ hT hw
  have h1 : 0 < S (NpP p) (fun x => -HpP p x) :=
    S_pos (continuous_NpP_x p) (continuous_HpP_x p).neg hx hN (neg_pos.mpr hH)
  have h2 : S (fun x => -NpP p x) (HpP p) = 0 := by
    apply S_zero
    rintro y hy ⟨hNy, hHy⟩
    simp only [NpP, HpP] at hN hH hNy hHy
    rw [he] at hN hH hNy hHy
    exact wall_excl (hκ 1) (hκ 2) (hκ 3) hT hd hx hy hN hH (neg_pos.mp hNy) hHy
  unfold pi1
  linarith

theorem pi1_neg {p : P} (hκ : ∀ j, 0 < p.1 j) (hT : 0 < Tp p) (hw : pi2 p = 0) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hN : NpP p y < 0) (hH : 0 < HpP p y) : pi1 p < 0 := by
  obtain ⟨he, hd⟩ := wall_data hκ hT hw
  have h1 : 0 < S (fun x => -NpP p x) (HpP p) :=
    S_pos (continuous_NpP_x p).neg (continuous_HpP_x p) hy (neg_pos.mpr hN) hH
  have h2 : S (NpP p) (fun x => -HpP p x) = 0 := by
    apply S_zero
    rintro x hx ⟨hNx, hHx⟩
    simp only [NpP, HpP] at hN hH hNx hHx
    rw [he] at hN hH hNx hHx
    exact wall_excl (hκ 1) (hκ 2) (hκ 3) hT hd hx hy hNx (neg_pos.mp hHx) hN hH
  unfold pi1
  linarith

theorem pi1_ne_zero {p : P} (hp : p ∈ N5.Omega W5) (hw : pi2 p = 0) : pi1 p ≠ 0 := by
  obtain ⟨hκ, hT, x1, x2, h1, h12, h2, hF1, hF2⟩ := roots_of_mem hp
  obtain ⟨he, hd⟩ := wall_data hκ hT hw
  have hF1' := hF1
  have hF2' := hF2
  unfold FsP at hF1' hF2'
  rw [he] at hF1' hF2'
  rcases wall_some (hκ 1) (hκ 3) hT hd h1 h12 h2 hF1' hF2' with ⟨x, hx, hN, hH⟩ | ⟨x, hx, hN, hH⟩
  · rw [← he] at hN hH
    exact (pi1_pos hκ hT hw hx hN hH).ne'
  · rw [← he] at hN hH
    exact (pi1_neg hκ hT hw hx hN hH).ne

/-! ## The explicit loop -/

/-- The fixed compatibility class `K - Y = -1/100`, `X + 2Y = 101/50`. -/
def c0 : Fin 2 → ℝ := ![-1 / 100, 101 / 50]

theorem Tp_c0 (κ : Fin 5 → ℝ) : Tp (κ, c0) = 2 := by
  simp [Tp, c0]; norm_num

theorem dp_c0 (κ : Fin 5 → ℝ) : dp (κ, c0) = 1 / 100 := by
  simp [dp, c0]; norm_num

theorem pi2_c0 (κ : Fin 5 → ℝ) : pi2 (κ, c0) = κ 3 * (8 / 10 ^ 10) - κ 4 := by
  unfold pi2; rw [Tp_c0, dp_c0]; norm_num; ring

def Fk (κ : Fin 5 → ℝ) (K : ℝ) : ℝ :=
  Fs (κ 0) (κ 1) (κ 2) (κ 3) (κ 4) K (2 - 2 * K) (K + 1 / 100)

theorem mem_of_witness {κ : Fin 5 → ℝ} (hκ : ∀ j, 0 < κ j) {K1 K2 : ℝ} (h0 : 0 < K1)
    (h12 : K1 < K2) (h2 : K2 < 1) (hn : Fk κ K1 < 0) (hp : 0 < Fk κ K2) :
    ((κ, c0) : P) ∈ N5.Omega W5 := by
  have hc : Continuous (Fk κ) := by unfold Fk Fs; fun_prop
  have h1 : Fk κ 1 < 0 := by
    have : Fk κ 1 = -(κ 4 * (101 / 100)) := by unfold Fk Fs; ring
    rw [this]; linarith [hκ 4]
  obtain ⟨Ka, hKa, hFa⟩ := intermediate_value_Ioo h12.le hc.continuousOn ⟨hn, hp⟩
  obtain ⟨Kb, hKb, hFb⟩ := intermediate_value_Ioo' h2.le hc.continuousOn ⟨h1, hp⟩
  have state : ∀ K : ℝ, 0 < K → K < 1 → Fk κ K = 0 →
      (∀ i, 0 < (![K, 2 - 2 * K, K + 1 / 100] : Fin 3 → ℝ) i) ∧
      W5.mulVec ![K, 2 - 2 * K, K + 1 / 100] = c0 ∧
      N5.IsSteadyState κ ![K, 2 - 2 * K, K + 1 / 100] := by
    intro K hK0 hK1 hF
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · rw [W5_iff]; constructor <;> simp [c0] <;> ring
    · rw [steady_iff]; simpa [Fk] using hF
  obtain ⟨pa, wa, sa⟩ := state Ka (by linarith [hKa.1]) (by linarith [hKa.2]) hFa
  obtain ⟨pb, wb, sb⟩ := state Kb (by linarith [hKb.1]) hKb.2 hFb
  refine ⟨hκ, _, _, ?_, pa, pb, wa, wb, sa, sb⟩
  intro he
  have := congrFun he 0
  simp at this
  linarith [hKa.2, hKb.1]

noncomputable def lin (κa κb : Fin 5 → ℝ) (s : ℝ) : Fin 5 → ℝ := fun j => (1 - s) * κa j + s * κb j

theorem lin_zero (κa κb : Fin 5 → ℝ) : lin κa κb 0 = κa := by funext j; simp [lin]
theorem lin_one (κa κb : Fin 5 → ℝ) : lin κa κb 1 = κb := by funext j; simp [lin]

theorem conv_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (1 - s) * a + s * b := by
  have h1 : 0 ≤ (1 - s) * a := mul_nonneg (by linarith [hs.2]) ha.le
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]; linarith
  · have := mul_pos h hb; linarith

theorem Fk_lin (κa κb : Fin 5 → ℝ) (s K : ℝ) :
    Fk (lin κa κb s) K = (1 - s) * Fk κa K + s * Fk κb K := by
  unfold Fk Fs lin; ring

theorem pi2_lin (κa κb : Fin 5 → ℝ) (s : ℝ) :
    pi2 (lin κa κb s, c0) = (1 - s) * pi2 (κa, c0) + s * pi2 (κb, c0) := by
  simp only [pi2_c0, lin]; ring

theorem seg_mem {κa κb : Fin 5 → ℝ} (ha : ∀ j, 0 < κa j) (hb : ∀ j, 0 < κb j) {K1 K2 : ℝ}
    (h0 : 0 < K1) (h12 : K1 < K2) (h2 : K2 < 1) (an : Fk κa K1 < 0) (ap : 0 < Fk κa K2)
    (bn : Fk κb K1 < 0) (bp : 0 < Fk κb K2) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((lin κa κb s, c0) : P) ∈ N5.Omega W5 := by
  apply mem_of_witness (κ := lin κa κb s) (fun j => conv_pos (ha j) (hb j) hs) h0 h12 h2
  · rw [Fk_lin]
    have := conv_pos (neg_pos.mpr an) (neg_pos.mpr bn) hs
    linarith
  · rw [Fk_lin]; exact conv_pos ap bp hs

abbrev Om : Set P := N5.Omega W5

noncomputable def segPath {κa κb : Fin 5 → ℝ} (ha : ((κa, c0) : P) ∈ Om) (hb : ((κb, c0) : P) ∈ Om)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ((lin κa κb s, c0) : P) ∈ Om) :
    Path (⟨(κa, c0), ha⟩ : Om) ⟨(κb, c0), hb⟩ where
  toFun s := ⟨(lin κa κb s, c0), h s s.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold lin
    fun_prop
  source' := Subtype.ext (by simp [lin_zero])
  target' := Subtype.ext (by simp [lin_one])

/-- The complex observable `π₁ + i π₂` on the multistationarity region. -/
noncomputable def obs : C(Om, ℂ) :=
  ⟨fun z => (pi1 z.1 : ℂ) + (pi2 z.1 : ℂ) * Complex.I, by
    have h1 := continuous_pi1
    have h2 := continuous_pi2
    fun_prop⟩

theorem obs_re (z : Om) : (obs z).re = pi1 z.1 := by simp [obs]
theorem obs_im (z : Om) : (obs z).im = pi2 z.1 := by simp [obs]

theorem obs_ne_zero (z : Om) : obs z ≠ 0 := by
  intro h
  have hre : pi1 z.1 = 0 := by rw [← obs_re, h]; rfl
  have him : pi2 z.1 = 0 := by rw [← obs_im, h]; rfl
  exact pi1_ne_zero z.2 him hre

/-- Along a segment: positive side of the slit. -/
theorem seg_slit_pos {κa κb : Fin 5 → ℝ} (ha : ((κa, c0) : P) ∈ Om) (hb : ((κb, c0) : P) ∈ Om)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ((lin κa κb s, c0) : P) ∈ Om)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, pi2 (lin κa κb s, c0) = 0 → 0 < pi1 (lin κa κb s, c0)) (t : I) :
    obs (segPath ha hb h t) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, obs_re, obs_im]
  by_cases h0 : pi2 (lin κa κb t, c0) = 0
  · exact Or.inl (hs t t.2 h0)
  · exact Or.inr h0

theorem seg_slit_neg {κa κb : Fin 5 → ℝ} (ha : ((κa, c0) : P) ∈ Om) (hb : ((κb, c0) : P) ∈ Om)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ((lin κa κb s, c0) : P) ∈ Om)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, pi2 (lin κa κb s, c0) = 0 → pi1 (lin κa κb s, c0) < 0) (t : I) :
    -obs (segPath ha hb h t) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, obs_re, obs_im]
  by_cases h0 : pi2 (lin κa κb t, c0) = 0
  · exact Or.inl (neg_pos.mpr (hs t t.2 h0))
  · exact Or.inr (neg_ne_zero.mpr h0)

theorem trans_forall {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path a b) (q : Path b c)
    {Q : X → Prop} (hp : ∀ t, Q (p t)) (hq : ∀ t, Q (q t)) (t : I) : Q (p.trans q t) := by
  have : p.trans q t ∈ range p ∪ range q := by
    rw [← Path.trans_range]; exact mem_range_self t
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact hp s
  · rw [← hs]; exact hq s

/-- wall conditions along segments -/
theorem wall_end {κa κb : Fin 5 → ℝ} (ha : pi2 (κa, c0) ≠ 0) (hb : pi2 (κb, c0) = 0) {s : ℝ}
    (h : pi2 (lin κa κb s, c0) = 0) : lin κa κb s = κb := by
  rw [pi2_lin, hb, mul_zero, add_zero] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · have : s = 1 := by linarith
    rw [this, lin_one]
  · exact absurd h1 ha

theorem wall_start {κa κb : Fin 5 → ℝ} (ha : pi2 (κa, c0) = 0) (hb : pi2 (κb, c0) ≠ 0) {s : ℝ}
    (h : pi2 (lin κa κb s, c0) = 0) : lin κa κb s = κa := by
  rw [pi2_lin, ha, mul_zero, zero_add] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · rw [h1, lin_zero]
  · exact absurd h1 hb

def mk5 (a b o c e : ℝ) : Fin 5 → ℝ := ![a, b, o, c, e]

theorem mk5_0 (a b o c e : ℝ) : mk5 a b o c e 0 = a := rfl
theorem mk5_1 (a b o c e : ℝ) : mk5 a b o c e 1 = b := rfl
theorem mk5_2 (a b o c e : ℝ) : mk5 a b o c e 2 = o := rfl
theorem mk5_3 (a b o c e : ℝ) : mk5 a b o c e 3 = c := rfl
theorem mk5_4 (a b o c e : ℝ) : mk5 a b o c e 4 = e := rfl

theorem Fk_mk5 (a b o c e K : ℝ) :
    Fk (mk5 a b o c e) K = Fs a b o c e K (2 - 2 * K) (K + 1 / 100) := rfl

theorem mk5_pos {a b o c e : ℝ} (ha : 0 < a) (hb : 0 < b) (ho : 0 < o) (hc : 0 < c)
    (he : 0 < e) : ∀ j, 0 < mk5 a b o c e j := by
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact ho
  · exact hc
  · exact he

def wA : Fin 5 → ℝ := mk5 (1 / 10 ^ 4) (1 / 10 ^ 6) (1 / 10 ^ 27) 1 (8 / 10 ^ 10)
def wB : Fin 5 → ℝ := mk5 (1 / 10 ^ 4) (1 / 10) (1 / 10 ^ 18) 1 (8 / 10 ^ 10)
def v1 : Fin 5 → ℝ := mk5 1 (1 / 10 ^ 6) (1 / 10 ^ 24) 1 (1 / 10 ^ 17)
def v2 : Fin 5 → ℝ := mk5 (1 / 10) (1 / 10 ^ 3) (1 / 10 ^ 21) 1 (1 / 10 ^ 14)
def u0 : Fin 5 → ℝ := mk5 (1 / 10) (1 / 10) (1 / 10 ^ 22) 1 (1 / 10 ^ 4)

theorem wA_pos : ∀ j, 0 < wA j := by
  unfold wA; exact mk5_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem wB_pos : ∀ j, 0 < wB j := by
  unfold wB; exact mk5_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem v1_pos : ∀ j, 0 < v1 j := by
  unfold v1; exact mk5_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem v2_pos : ∀ j, 0 < v2 j := by
  unfold v2; exact mk5_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem u0_pos : ∀ j, 0 < u0 j := by
  unfold u0; exact mk5_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem seg1 : ∀ s ∈ Icc (0 : ℝ) 1, ((lin v1 wA s, c0) : P) ∈ Om :=
  seg_mem v1_pos wA_pos (K1 := 3 / 10 ^ 12) (K2 := 1 / 500000) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [v1, Fk_mk5]; norm_num [Fs]) (by simp only [v1, Fk_mk5]; norm_num [Fs])
    (by simp only [wA, Fk_mk5]; norm_num [Fs]) (by simp only [wA, Fk_mk5]; norm_num [Fs])

theorem seg2 : ∀ s ∈ Icc (0 : ℝ) 1, ((lin wA u0 s, c0) : P) ∈ Om :=
  seg_mem wA_pos u0_pos (K1 := 1 / 10 ^ 12) (K2 := 1 / 10 ^ 4) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [wA, Fk_mk5]; norm_num [Fs]) (by simp only [wA, Fk_mk5]; norm_num [Fs])
    (by simp only [u0, Fk_mk5]; norm_num [Fs]) (by simp only [u0, Fk_mk5]; norm_num [Fs])

theorem seg3 : ∀ s ∈ Icc (0 : ℝ) 1, ((lin v1 v2 s, c0) : P) ∈ Om :=
  seg_mem v1_pos v2_pos (K1 := 99 / 100) (K2 := 999993 / 10 ^ 6) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [v1, Fk_mk5]; norm_num [Fs]) (by simp only [v1, Fk_mk5]; norm_num [Fs])
    (by simp only [v2, Fk_mk5]; norm_num [Fs]) (by simp only [v2, Fk_mk5]; norm_num [Fs])

theorem seg4 : ∀ s ∈ Icc (0 : ℝ) 1, ((lin v2 wB s, c0) : P) ∈ Om :=
  seg_mem v2_pos wB_pos (K1 := 7 / 10) (K2 := 1999 / 2000) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [v2, Fk_mk5]; norm_num [Fs]) (by simp only [v2, Fk_mk5]; norm_num [Fs])
    (by simp only [wB, Fk_mk5]; norm_num [Fs]) (by simp only [wB, Fk_mk5]; norm_num [Fs])

theorem seg5 : ∀ s ∈ Icc (0 : ℝ) 1, ((lin wB u0 s, c0) : P) ∈ Om :=
  seg_mem wB_pos u0_pos (K1 := 7 / 10) (K2 := 19 / 20) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [wB, Fk_mk5]; norm_num [Fs]) (by simp only [wB, Fk_mk5]; norm_num [Fs])
    (by simp only [u0, Fk_mk5]; norm_num [Fs]) (by simp only [u0, Fk_mk5]; norm_num [Fs])

theorem mem_v1 : ((v1, c0) : P) ∈ Om := by simpa [lin_zero] using seg1 0 ⟨le_rfl, zero_le_one⟩
theorem mem_wA : ((wA, c0) : P) ∈ Om := by simpa [lin_one] using seg1 1 ⟨zero_le_one, le_rfl⟩
theorem mem_u0 : ((u0, c0) : P) ∈ Om := by simpa [lin_one] using seg2 1 ⟨zero_le_one, le_rfl⟩
theorem mem_v2 : ((v2, c0) : P) ∈ Om := by simpa [lin_one] using seg3 1 ⟨zero_le_one, le_rfl⟩
theorem mem_wB : ((wB, c0) : P) ∈ Om := by simpa [lin_one] using seg4 1 ⟨zero_le_one, le_rfl⟩

theorem pi2_wA : pi2 (wA, c0) = 0 := by
  rw [pi2_c0]; simp only [wA, mk5_3, mk5_4]; norm_num
theorem pi2_wB : pi2 (wB, c0) = 0 := by
  rw [pi2_c0]; simp only [wB, mk5_3, mk5_4]; norm_num
theorem pi2_v1 : 0 < pi2 (v1, c0) := by
  rw [pi2_c0]; simp only [v1, mk5_3, mk5_4]; norm_num
theorem pi2_v2 : 0 < pi2 (v2, c0) := by
  rw [pi2_c0]; simp only [v2, mk5_3, mk5_4]; norm_num
theorem pi2_u0 : pi2 (u0, c0) < 0 := by
  rw [pi2_c0]; simp only [u0, mk5_3, mk5_4]; norm_num

theorem pi1_wA : 0 < pi1 (wA, c0) := by
  apply pi1_pos (p := (wA, c0)) wA_pos (by rw [Tp_c0]; norm_num) pi2_wA
    (x := 1 - 1 / 10 ^ 11) ⟨by norm_num, by norm_num⟩
  · unfold NpP; rw [Tp_c0, dp_c0]
    simp only [wA, mk5_0, mk5_1, mk5_3, mk5_4]; norm_num [Np, Yc]
  · unfold HpP; rw [Tp_c0, dp_c0]
    simp only [wA, mk5_1, mk5_2, mk5_3, mk5_4]; norm_num [Hp, Yc]

theorem pi1_wB : pi1 (wB, c0) < 0 := by
  apply pi1_neg (p := (wB, c0)) wB_pos (by rw [Tp_c0]; norm_num) pi2_wB
    (y := 1 - 1 / 10 ^ 11) ⟨by norm_num, by norm_num⟩
  · unfold NpP; rw [Tp_c0, dp_c0]
    simp only [wB, mk5_0, mk5_1, mk5_3, mk5_4]; norm_num [Np, Yc]
  · unfold HpP; rw [Tp_c0, dp_c0]
    simp only [wB, mk5_1, mk5_2, mk5_3, mk5_4]; norm_num [Hp, Yc]

/-- The multistationarity region of `N5` is not contractible. -/
theorem N5_not_contractible : ¬ ContractibleSpace ↥(N5.Omega W5) := by
  let pc : Path (⟨(v1, c0), mem_v1⟩ : Om) ⟨(u0, c0), mem_u0⟩ :=
    (segPath mem_v1 mem_wA seg1).trans (segPath mem_wA mem_u0 seg2)
  let pd : Path (⟨(v1, c0), mem_v1⟩ : Om) ⟨(u0, c0), mem_u0⟩ :=
    ((segPath mem_v1 mem_v2 seg3).trans (segPath mem_v2 mem_wB seg4)).trans
      (segPath mem_wB mem_u0 seg5)
  apply slit_obstruction obs obs_ne_zero pc pd
  · rw [obs_im]; exact pi2_v1
  · rw [obs_im]; exact pi2_u0
  · apply trans_forall (Q := fun z => obs z ∈ Complex.slitPlane)
    · apply seg_slit_pos
      intro s _ h
      rw [wall_end pi2_v1.ne' pi2_wA h]; exact pi1_wA
    · apply seg_slit_pos
      intro s _ h
      rw [wall_start pi2_wA pi2_u0.ne h]; exact pi1_wA
  · apply trans_forall (Q := fun z => -obs z ∈ Complex.slitPlane)
    · apply trans_forall (Q := fun z => -obs z ∈ Complex.slitPlane)
      · apply seg_slit_neg
        intro s hs h
        rw [pi2_lin] at h
        have := conv_pos pi2_v1 pi2_v2 hs
        linarith
      · apply seg_slit_neg
        intro s _ h
        rw [wall_end pi2_v2.ne' pi2_wB h]; exact pi1_wB
    · apply seg_slit_neg
      intro s _ h
      rw [wall_start pi2_wB pi2_u0.ne h]; exact pi1_wB

end TelekFeliuProof
