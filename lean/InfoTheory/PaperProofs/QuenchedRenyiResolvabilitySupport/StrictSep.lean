import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Threshold

/-!
# Theorem 4(3): exact strict-separation criterion, and the constant-moment case of Theorem 3(3)
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Sep

variable (P : X → ℝ) (hP : ∀ x, 0 < P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

theorem Rth_le_Djoint {r : ℝ} (hr : 2 ≤ r) : Rth P W r ≤ Djoint P W r := by
  apply csInf_le (Rth_set_bdd P hP hP1 W hW hW1 hν hr)
  refine ⟨1, ⟨by rw [div_lt_one (by linarith)]; linarith, le_rfl⟩, ?_⟩
  simp only [one_mul]; rfl

/-- Theorem 3(3), constant-moment case: if `a_2` and `a_α` are constant, then `E_iid = Ē`
for every `R > D_α(P_XY‖P_X P_Y)`. -/
theorem quenched_eq_annealed_const {α R : ℝ} (hα : 2 ≤ α) (hR : Djoint P W α < R) {c2 ca : ℝ}
    (h2 : ∀ x, aMom P W 2 x = c2) (ha : ∀ x, aMom P W α x = ca) :
    Eiid P W α R = Eann P W α R :=
  quenched_eq_annealed_large_rate P hP hP1 W hW hW1 hν hα hR
    (hfun_tilt_const P hP hP1 W hW hW1 hν le_rfl h2
      (le_trans (Djoint_mono P hP hP1 W hW hW1 hν hα) hR.le))
    (hfun_tilt_const P hP hP1 W hW hW1 hν hα ha hR.le)

/-- Equality case of the monotonicity `D_2 ≤ D_α`: the likelihood ratio is constant on the
support of `P_XY`, so `a_α` is constant. -/
theorem aMom_const_of_Djoint_eq {α : ℝ} (hα : 2 < α) (heq : Djoint P W 2 = Djoint P W α) :
    ∃ c, ∀ x, aMom P W α x = c := by
  have hα1 : 1 < α - 1 := by linarith
  set w : X × Y → ℝ := fun p => P p.1 * W p.1 p.2
  set v : X × Y → ℝ := fun p => lr P W p.1 p.2
  have hw0 : ∀ p, 0 ≤ w p := fun p => mul_nonneg (hP _).le (hW _ _)
  have hw1 : ∑ p, w p = 1 := joint_weights_sum P hP hP1 W hW hW1 hν
  have hv0 : ∀ p, 0 ≤ v p := fun p => lr_nonneg P W hW hν _ _
  have hZ2 : Zf P W 2 1 = ∑ p, w p * v p := by
    rw [Zf_one_eq P hP hP1 W hW hW1 hν le_rfl]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [w, v]
    norm_num
  have hZa : Zf P W α 1 = ∑ p, w p * v p ^ (α - 1) :=
    Zf_one_eq P hP hP1 W hW hW1 hν hα.le
  have hZ2p := Zf_pos P hP hP1 W hW hW1 hν (le_refl (2:ℝ)) 1
  have hZap := Zf_pos P hP hP1 W hW hW1 hν hα.le 1
  -- `Z_2(1)^{α-1} = Z_α(1)`
  have hpow : Zf P W 2 1 ^ (α - 1) = Zf P W α 1 := by
    unfold Djoint at heq
    rw [show (2:ℝ) - 1 = 1 by norm_num, div_one] at heq
    have hl : Real.logb 2 (Zf P W 2 1 ^ (α - 1)) = Real.logb 2 (Zf P W α 1) := by
      have hne : α - 1 ≠ 0 := by linarith
      rw [Real.logb_rpow_eq_mul_logb_of_pos hZ2p, heq]
      field_simp
    have := Real.logb_injOn_pos (b := 2) (by norm_num) (Set.mem_Ioi.mpr (rpow_pos_of_pos hZ2p _))
      (Set.mem_Ioi.mpr hZap) hl
    exact this
  have hJ := (strictConvexOn_rpow hα1).map_sum_eq_iff_of_nonneg (t := Finset.univ) (w := w)
    (p := v) (fun p _ => hw0 p) hw1 (fun p _ => Set.mem_Ici.mpr (hv0 p))
  simp only [smul_eq_mul] at hJ
  rw [← hZ2, ← hZa] at hJ
  have hall := hJ.mp hpow
  -- a point of positive weight
  obtain ⟨p0, hp0⟩ : ∃ p0, w p0 ≠ 0 := by
    by_contra h; push_neg at h
    simp [h] at hw1
  refine ⟨v p0 ^ (α - 1), fun x => ?_⟩
  unfold aMom lrMoment
  have e : ∀ y, outLaw P W y * lr P W x y ^ α = W x y * v p0 ^ (α - 1) := by
    intro y
    rw [nu_lr_rpow P hP hP1 W hW hW1 hν (by linarith) x y]
    rcases (hW x y).lt_or_eq with hpos | hzero
    · have hwxy : w (x, y) ≠ 0 := (mul_pos (hP x) hpos).ne'
      have := hall (Finset.mem_univ (x, y)) hwxy (Finset.mem_univ p0) hp0
      simp only [v] at this ⊢
      rw [this]
    · rw [← hzero]; simp
  simp_rw [e]
  rw [← Finset.sum_mul, hW1, one_mul]

/-- Theorem 4(3): `R_qu < D_α(P_XY‖P_X P_Y)` iff `E_{Q_α}[log₂ a_α(X)] > α D_α(P_XY‖P_X P_Y)`. -/
theorem strict_sep_iff {α : ℝ} (hα : 2 ≤ α) :
    Rqu P W α < Djoint P W α ↔ α * Djoint P W α < hfun P W α (tilt P W α 1) := by
  set D := Djoint P W α
  have hD0 : 0 ≤ D := Djoint_nonneg P hP hP1 W hW hW1 hν hα
  have hphi : phi P W α D 1 = 0 := by
    rw [phi_one P hP hP1 W hW hW1 hν hα]; ring
  have hge : phi P W α D 1 ≤ Edual P W α D :=
    phi_le_Edual P hP hP1 W hW hW1 hν hα D ⟨zero_le_one, le_rfl⟩
  have hcrit := Edual_eq_phi_one_iff P hP hP1 W hW hW1 hν hα D
  -- the α-branch
  have hA : Rth P W α < D ↔ α * D < hfun P W α (tilt P W α 1) := by
    constructor
    · intro h
      have hpos := Edual_pos_of_gt P hP hP1 W hW hW1 hν hα h
      by_contra hc; push_neg at hc
      have := hcrit.mpr hc
      linarith
    · intro h
      have hne : Edual P W α D ≠ phi P W α D 1 := fun he => by
        have := hcrit.mp he; linarith
      have hpos : 0 < Edual P W α D := lt_of_le_of_ne (by linarith) (by
        intro h0; apply hne; linarith)
      exact gt_of_Edual_pos P hP hP1 W hW hW1 hν hα hD0 hpos
  unfold Rqu
  rw [max_lt_iff]
  constructor
  · rintro ⟨-, h⟩; exact hA.mp h
  · intro h
    refine ⟨?_, hA.mpr h⟩
    have hle2 := Rth_le_Djoint P hP hP1 W hW hW1 hν (le_refl (2:ℝ))
    have hmono := Djoint_mono P hP hP1 W hW hW1 hν hα
    rcases hmono.lt_or_eq with hlt | heq
    · exact lt_of_le_of_lt hle2 hlt
    · rcases hα.lt_or_eq with hα2 | hα2
      · exfalso
        obtain ⟨c, hc⟩ := aMom_const_of_Djoint_eq P hP hP1 W hW hW1 hν hα2 heq
        have := hfun_tilt_const P hP hP1 W hW hW1 hν hα hc (R := D) le_rfl
        linarith
      · have h' := hA.mpr h
        rwa [← hα2] at h'

end Sep

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
