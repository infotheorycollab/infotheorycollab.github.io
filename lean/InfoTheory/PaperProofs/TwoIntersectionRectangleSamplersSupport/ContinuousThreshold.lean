import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.FiniteDistributions
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.NisanWigderson

/-! Lemma 2 (Hereditary monochromatic rectangles via continuous sampling),
Theorem 2 (Continuous `[0, 1]^d` nonnegative-threshold communication bound & `a = 0` saving),
and Corollary 1 (Recovery of the nonnegative-rank communication bound). -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators

/-- Positive-orientation continuous `[0, 1]^d` threshold factorization (Eq. `pos-orient`). -/
def HasThresholdFactorization {X Y : Type*} (M : X → Y → Bool) (d : ℕ) (a b : ℝ)
    (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) : Prop :=
  0 < d ∧ 0 ≤ a ∧ a < b ∧ b ≤ d ∧
    (∀ x i, 0 ≤ u x i ∧ u x i ≤ 1) ∧
    (∀ y i, 0 ≤ v y i ∧ v y i ≤ 1) ∧
    (∀ x y, M x y = true → b ≤ ∑ i : Fin d, u x i * v y i) ∧
    (∀ x y, M x y = false → ∑ i : Fin d, u x i * v y i ≤ a)

/-- Single-draw continuous coordinate sampler on `[0, 1]^d`, realized as a finite `ProbDist`. -/
noncomputable def continuousCoordLaw {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    {d : ℕ} (hd : 0 < d) (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ)
    (hu : ∀ x i, 0 ≤ u x i ∧ u x i ≤ 1) (hv : ∀ y i, 0 ≤ v y i ∧ v y i ≤ 1) :
    ProbDist (Rectangle X Y) :=
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  bindLaw (ProbDist.uniform : ProbDist (Fin d)) fun i =>
    (bernoulliSetLaw (fun x => u x i) (fun x => hu x i)).prod
    (bernoulliSetLaw (fun y => v y i) (fun y => hv y i))

/-- Exact inclusion probability (Eq. `cont-inc`): `Pr[(x, y) ∈ A × B] = (⟨u_x, v_y⟩ / d)^s`. -/
theorem continuousSampler_acceptance {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    {d : ℕ} (hd : 0 < d) (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ)
    (hu : ∀ x i, 0 ≤ u x i ∧ u x i ≤ 1) (hv : ∀ y i, 0 ≤ v y i ∧ v y i ≤ 1)
    (s : ℕ) (x : X) (y : Y) :
    acceptance (repeatLaw (continuousCoordLaw hd u v hu hv) s) x y =
      ((∑ i : Fin d, u x i * v y i) / (d : ℝ)) ^ s := by
  rw [acceptance_repeatLaw]
  congr 1
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold continuousCoordLaw
  rw [acceptance_bindLaw]
  simp_rw [acceptance_bernoulliProd]
  simp only [ProbDist.uniform, Fintype.card_fin]
  rw [← Finset.mul_sum, one_div, inv_mul_eq_div]

/-- Finite averaging principle: if `∑ ω, P.pmf ω * f ω ≥ c`, there exists `ω` with `P.pmf ω > 0` and `f ω ≥ c`. -/
private lemma exists_pos_ge_of_expectation_ge {Ω : Type*} [Fintype Ω]
    (P : ProbDist Ω) (f : Ω → ℝ) (c : ℝ)
    (h : c ≤ ∑ ω : Ω, P.pmf ω * f ω) :
    ∃ ω : Ω, 0 < P.pmf ω ∧ c ≤ f ω := by
  by_contra hno
  push Not at hno
  have hlt : ∑ ω : Ω, P.pmf ω * f ω < ∑ ω : Ω, P.pmf ω * c := by
    have hne : ∃ ω : Ω, 0 < P.pmf ω := by
      by_contra hall
      push Not at hall
      have h0 : ∑ ω : Ω, P.pmf ω = 0 :=
        Finset.sum_eq_zero fun ω _ => le_antisymm (hall ω) (P.nonneg ω)
      linarith [P.sum_one]
    obtain ⟨ω₀, hω₀⟩ := hne
    apply Finset.sum_lt_sum
    · intro ω _
      by_cases hp : 0 < P.pmf ω
      · exact mul_le_mul_of_nonneg_left (hno ω hp).le hp.le
      · have h0 : P.pmf ω = 0 := le_antisymm (not_lt.mp hp) (P.nonneg ω)
        simp [h0]
    · exact ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hno ω₀ hω₀) hω₀⟩
  rw [← Finset.sum_mul, P.sum_one, one_mul] at hlt
  linarith

/-- Helper: lift a monochromatic rectangle from `subMatrix M X' Y'` to `X' × Y'`. -/
private lemma lift_mono_rect {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (X' : Finset X) (Y' : Finset Y)
    (A' : Finset X') (B' : Finset Y') (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hmono : IsMonochromatic (subMatrix M X' Y') A' B') :
    let A := A'.image Subtype.val
    let B := B'.image Subtype.val
    A ⊆ X' ∧ B ⊆ Y' ∧ A.Nonempty ∧ B.Nonempty ∧ IsMonochromatic M A B ∧
      A.card = A'.card ∧ B.card = B'.card := by
  dsimp only
  refine ⟨?_, ?_, hA'.image _, hB'.image _, ?_,
    Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective⟩
  · intro x hx; rw [Finset.mem_image] at hx; obtain ⟨a, _, rfl⟩ := hx; exact a.2
  · intro y hy; rw [Finset.mem_image] at hy; obtain ⟨b, _, rfl⟩ := hy; exact b.2
  · obtain ⟨c, hc⟩ := hmono
    refine ⟨c, fun x hx y hy => ?_⟩
    rw [Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hc a ha b hb

private lemma subMatrix_rank_le_full {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (X' : Finset X) (Y' : Finset Y) :
    (boolMatrix (subMatrix M X' Y')).rank ≤ (boolMatrix M).rank := by
  classical
  have h1 := subMatrix_rank_le M (Finset.subset_univ X') (Finset.subset_univ Y')
  let P : Matrix (Finset.univ : Finset X) X ℝ := fun a x => if a.1 = x then 1 else 0
  let Q : Matrix Y (Finset.univ : Finset Y) ℝ := fun y b => if y = b.1 then 1 else 0
  have h2 : boolMatrix (subMatrix M Finset.univ Finset.univ) = P * boolMatrix M * Q := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [P, Q, boolMatrix, subMatrix]
    rw [Finset.sum_eq_single b.1]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single a.1]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (boolMatrix (subMatrix M Finset.univ Finset.univ)).rank ≤ (boolMatrix M).rank := by
    rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact h1.trans h3

private lemma hereditary_rectangles_continuous_pos {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {d : ℕ} {a b : ℝ} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hfac : HasThresholdFactorization M d a b u v)
    (hr1 : 1 ≤ (boolMatrix M).rank) (_ha_pos : 0 < a) :
    let r' : ℕ := (boolMatrix M).rank
    let R : ℝ := (r' + 1 : ℕ)
    let g : ℝ := b - a
    let s_tot : ℕ := ⌈(b / g) * Real.log (32 * R ^ 2)⌉₊
    let β : ℝ := (b / (d : ℝ)) ^ s_tot
    HasHereditaryMonoRect M (β / (32 * R)) := by
  classical
  dsimp only
  obtain ⟨hd, ha0, hab, hbd, hu, hv, hM1, hM0⟩ := hfac
  set r' : ℕ := (boolMatrix M).rank
  set R : ℝ := ((r' + 1 : ℕ) : ℝ)
  set g : ℝ := b - a
  set s_tot : ℕ := ⌈(b / g) * Real.log (32 * R ^ 2)⌉₊
  set β : ℝ := (b / (d : ℝ)) ^ s_tot
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb_pos : 0 < b := lt_of_le_of_lt ha0 hab
  have hg_pos : 0 < g := sub_pos.mpr hab
  have hR_ge2 : (2 : ℝ) ≤ R := by
    dsimp only [R]; have : 2 ≤ r' + 1 := by omega
    exact_mod_cast this
  have hR_pos : 0 < R := by linarith
  have hbd_le1 : b / (d : ℝ) ≤ 1 := (div_le_one hdR).mpr hbd
  have hβ_le1 : β ≤ 1 := pow_le_one₀ (div_nonneg hb_pos.le hdR.le) hbd_le1
  have hβ_pos : 0 < β := pow_pos (div_pos hb_pos hdR) _
  intro X' Y' hXne hYne
  have : Nonempty X' := ⟨⟨hXne.choose, hXne.choose_spec⟩⟩
  have : Nonempty Y' := ⟨⟨hYne.choose, hYne.choose_spec⟩⟩
  set N := subMatrix M X' Y'
  set tot : ℝ := (X'.card : ℝ) * (Y'.card : ℝ)
  have htot_pos : 0 < tot := by
    have h1 : (0 : ℝ) < X'.card := by exact_mod_cast hXne.card_pos
    have h2 : (0 : ℝ) < Y'.card := by exact_mod_cast hYne.card_pos
    positivity
  set onesCard : ℕ := (Finset.univ.filter fun p : X' × Y' => N p.1 p.2 = true).card
  set δ : ℝ := (onesCard : ℝ) / tot
  by_cases hlow : δ ≤ 1 / (4 * R)
  · have hdens : ((Finset.univ.filter fun p : X' × Y' => N p.1 p.2 = true).card : ℝ) /
        ((Fintype.card X' : ℝ) * (Fintype.card Y' : ℝ)) ≤ 1 / (4 * ((r' + 1 : ℕ) : ℝ)) := by
      simpa [Fintype.card_coe, tot, R, δ, onesCard] using hlow
    obtain ⟨A', B', hAne', hBne', hmono', harea'⟩ :=
      minority_density_rank_cleanup N r' (subMatrix_rank_le_full M X' Y') (Or.inl hdens)
    obtain ⟨hAX, hBY, hAne, hBne, hmono, hAc, hBc⟩ := lift_mono_rect M X' Y' A' B' hAne' hBne' hmono'
    refine ⟨A'.image Subtype.val, B'.image Subtype.val, hAX, hBY, hAne, hBne, hmono, ?_⟩
    rw [hAc, hBc]
    have hgam_le : β / (32 * R) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    simp only [Fintype.card_coe] at harea'
    nlinarith
  · push Not at hlow
    let u' : X' → Fin d → ℝ := fun x i => u x.1 i
    let v' : Y' → Fin d → ℝ := fun y i => v y.1 i
    let P := repeatLaw (continuousCoordLaw hd u' v' (fun x => hu x.1) (fun y => hv y.1)) s_tot
    let U (Rab : Rectangle X' Y') : ℝ :=
      ((Finset.univ.filter fun p : X' × Y' => Contains Rab p.1 p.2 ∧ N p.1 p.2 = true).card : ℝ) / tot
    let V (Rab : Rectangle X' Y') : ℝ :=
      ((Finset.univ.filter fun p : X' × Y' => Contains Rab p.1 p.2 ∧ N p.1 p.2 = false).card : ℝ) / tot
    have hEU : ∑ Rab : Rectangle X' Y', P.pmf Rab * U Rab =
        (∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = true), acceptance P p.1 p.2) / tot := by
      have h1 (Rab : Rectangle X' Y') :
          U Rab = (∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = true),
            if Contains Rab p.1 p.2 then (1 : ℝ) else 0) / tot := by
        unfold U
        congr 1
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp [and_comm]
      simp_rw [h1, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
    have hEV : ∑ Rab : Rectangle X' Y', P.pmf Rab * V Rab =
        (∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = false), acceptance P p.1 p.2) / tot := by
      have h1 (Rab : Rectangle X' Y') :
          V Rab = (∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = false),
            if Contains Rab p.1 p.2 then (1 : ℝ) else 0) / tot := by
        unfold V
        congr 1
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp [and_comm]
      simp_rw [h1, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
    have hEU_lb : β * δ ≤ ∑ Rab : Rectangle X' Y', P.pmf Rab * U Rab := by
      rw [hEU]
      have hsum : (onesCard : ℝ) * β ≤
          ∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = true), acceptance P p.1 p.2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        have hNp : M p.1.1 p.2.1 = true := (Finset.mem_filter.mp hp).2
        rw [continuousSampler_acceptance]
        exact pow_le_pow_left₀ (div_nonneg hb_pos.le hdR.le)
          (div_le_div_of_nonneg_right (hM1 p.1.1 p.2.1 hNp) hdR.le) _
      calc β * δ = ((onesCard : ℝ) * β) / tot := by dsimp [δ]; ring
        _ ≤ _ := div_le_div_of_nonneg_right hsum htot_pos.le
    have hEV_ub : ∑ Rab : Rectangle X' Y', P.pmf Rab * V Rab ≤ β / (32 * R ^ 2) := by
      rw [hEV]
      have hacc0 (p : X' × Y') (hp : N p.1 p.2 = false) :
          acceptance P p.1 p.2 ≤ β / (32 * R ^ 2) := by
        rw [continuousSampler_acceptance]
        have hle_ad : (∑ i : Fin d, u' p.1 i * v' p.2 i) / (d : ℝ) ≤ a / (d : ℝ) :=
          div_le_div_of_nonneg_right (hM0 p.1.1 p.2.1 hp) hdR.le
        have hnonneg : 0 ≤ (∑ i : Fin d, u' p.1 i * v' p.2 i) / (d : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hu p.1.1 i).1 (hv p.2.1 i).1) hdR.le
        have hpow1 : ((∑ i : Fin d, u' p.1 i * v' p.2 i) / (d : ℝ)) ^ s_tot ≤ (a / (d : ℝ)) ^ s_tot :=
          pow_le_pow_left₀ hnonneg hle_ad _
        have ha_eq : a / (d : ℝ) = (b / (d : ℝ)) * (1 - g / b) := by
          dsimp [g]; field_simp [hb_pos.ne', hdR.ne']; ring
        have hexp_gap : (1 - g / b) ^ s_tot ≤ 1 / (32 * R ^ 2) := by
          have h1 := Real.add_one_le_exp (-(g / b))
          have h2 : (1 - g / b) ^ s_tot ≤ (Real.exp (-(g / b))) ^ s_tot :=
            pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hb_pos]; dsimp [g]; linarith) (by linarith) _
          rw [← Real.exp_nat_mul] at h2
          have hs_ge : (b / g) * Real.log (32 * R ^ 2) ≤ (s_tot : ℝ) := Nat.le_ceil _
          have hmul : Real.log (32 * R ^ 2) ≤ (s_tot : ℝ) * (g / b) := by
            have := mul_le_mul_of_nonneg_right hs_ge (div_nonneg hg_pos.le hb_pos.le)
            have hcancel : (b / g) * Real.log (32 * R ^ 2) * (g / b) = Real.log (32 * R ^ 2) := by
              field_simp [hb_pos.ne', hg_pos.ne']
            linarith
          calc (1 - g / b) ^ s_tot
              ≤ Real.exp ((s_tot : ℝ) * -(g / b)) := h2
            _ ≤ Real.exp (-Real.log (32 * R ^ 2)) := Real.exp_le_exp.mpr (by linarith)
            _ = 1 / (32 * R ^ 2) := by
                rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
        calc ((∑ i : Fin d, u' p.1 i * v' p.2 i) / (d : ℝ)) ^ s_tot
            ≤ (a / (d : ℝ)) ^ s_tot := hpow1
          _ = β * (1 - g / b) ^ s_tot := by rw [ha_eq, mul_pow]
          _ ≤ β * (1 / (32 * R ^ 2)) := mul_le_mul_of_nonneg_left hexp_gap hβ_pos.le
          _ = β / (32 * R ^ 2) := by ring
      have hsum : ∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = false), acceptance P p.1 p.2 ≤
          tot * (β / (32 * R ^ 2)) := by
        have hcard_le : ((Finset.univ.filter fun p : X' × Y' => N p.1 p.2 = false).card : ℝ) ≤ tot := by
          have h1 : (Finset.univ.filter fun p : X' × Y' => N p.1 p.2 = false).card ≤ Fintype.card (X' × Y') :=
            Finset.card_le_univ _
          have h2 : Fintype.card (X' × Y') = X'.card * Y'.card := by simp [Fintype.card_prod]
          rw [h2] at h1
          dsimp only [tot]; exact_mod_cast h1
        calc ∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = false), acceptance P p.1 p.2
            ≤ ∑ _p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = false), (β / (32 * R ^ 2)) :=
              Finset.sum_le_sum fun p hp => hacc0 p (Finset.mem_filter.mp hp).2
          _ = ((Finset.univ.filter fun p : X' × Y' => N p.1 p.2 = false).card : ℝ) * (β / (32 * R ^ 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ tot * (β / (32 * R ^ 2)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      calc (∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = false), acceptance P p.1 p.2) / tot
          ≤ (tot * (β / (32 * R ^ 2))) / tot := div_le_div_of_nonneg_right hsum htot_pos.le
        _ = β / (32 * R ^ 2) := by field_simp [htot_pos.ne']
    have hcomb : β / (8 * R) ≤ ∑ Rab : Rectangle X' Y', P.pmf Rab * (U Rab - 4 * R * V Rab) := by
      have hlin : ∑ Rab : Rectangle X' Y', P.pmf Rab * (U Rab - 4 * R * V Rab) =
          (∑ Rab, P.pmf Rab * U Rab) - 4 * R * (∑ Rab, P.pmf Rab * V Rab) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro Rab _; ring
      rw [hlin]
      have h4R : 4 * R * (β / (32 * R ^ 2)) = β / (8 * R) := by field_simp [hR_pos.ne']; ring
      have h1 : β / (4 * R) ≤ β * δ := by
        have := mul_le_mul_of_nonneg_left hlow.le hβ_pos.le
        linarith [show β * (1 / (4 * R)) = β / (4 * R) by ring]
      have h2 : 4 * R * (∑ Rab, P.pmf Rab * V Rab) ≤ β / (8 * R) := by
        calc 4 * R * (∑ Rab, P.pmf Rab * V Rab)
            ≤ 4 * R * (β / (32 * R ^ 2)) := mul_le_mul_of_nonneg_left hEV_ub (by positivity)
          _ = β / (8 * R) := h4R
      have hdiff : β / (4 * R) - β / (8 * R) = β / (8 * R) := by ring
      linarith
    obtain ⟨Rab, _, hRab⟩ := exists_pos_ge_of_expectation_ge P (fun Rab => U Rab - 4 * R * V Rab) (β / (8 * R)) hcomb
    have hU_nn : 0 ≤ U Rab := by dsimp [U]; positivity
    have hV_nn : 0 ≤ V Rab := by dsimp [V]; positivity
    have hU_pos : β / (8 * R) ≤ U Rab := by nlinarith
    have hV_le : 4 * R * V Rab ≤ U Rab := by
      have : 0 ≤ β / (8 * R) := by positivity
      linarith
    have hUV_eq : U Rab + V Rab = ((Rab.1.card : ℝ) * (Rab.2.card : ℝ)) / tot := by
      dsimp [U, V]
      rw [← add_div]
      congr 1
      have hpart :
          (Finset.univ.filter fun p : X' × Y' => Contains Rab p.1 p.2 ∧ N p.1 p.2 = true).card +
          (Finset.univ.filter fun p : X' × Y' => Contains Rab p.1 p.2 ∧ N p.1 p.2 = false).card =
          (Rab.1 ×ˢ Rab.2).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product]
          unfold Contains
          cases h : N p.1 p.2 <;> simp [h]
        · rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h1.2] at h2; exact Bool.noConfusion h2.2
      rw [Finset.card_product] at hpart
      exact_mod_cast hpart
    have harea_AB : β / (8 * R) * tot ≤ (Rab.1.card : ℝ) * (Rab.2.card : ℝ) := by
      have h1 : β / (8 * R) ≤ ((Rab.1.card : ℝ) * (Rab.2.card : ℝ)) / tot := by linarith
      exact (le_div_iff₀ htot_pos).mp h1
    have hAB_pos : 0 < Rab.1.card * Rab.2.card := by
      have hpos : (0 : ℝ) < (Rab.1.card : ℝ) * (Rab.2.card : ℝ) := lt_of_lt_of_le (by positivity) harea_AB
      exact_mod_cast hpos
    have hA1_ne : Rab.1.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hAB_pos)
    have hB1_ne : Rab.2.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hAB_pos)
    let A1 := Rab.1.image Subtype.val
    let B1 := Rab.2.image Subtype.val
    have hA1_sub : A1 ⊆ X' := fun x hx => by
      rw [Finset.mem_image] at hx; obtain ⟨a, _, rfl⟩ := hx; exact a.2
    have hB1_sub : B1 ⊆ Y' := fun y hy => by
      rw [Finset.mem_image] at hy; obtain ⟨b, _, rfl⟩ := hy; exact b.2
    have hA1_card : A1.card = Rab.1.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hB1_card : B1.card = Rab.2.card := Finset.card_image_of_injective _ Subtype.val_injective
    have : Nonempty A1 := ⟨⟨(hA1_ne.image Subtype.val).choose, (hA1_ne.image Subtype.val).choose_spec⟩⟩
    have : Nonempty B1 := ⟨⟨(hB1_ne.image Subtype.val).choose, (hB1_ne.image Subtype.val).choose_spec⟩⟩
    have h0dens : ((Finset.univ.filter fun p : A1 × B1 => subMatrix M A1 B1 p.1 p.2 = false).card : ℝ) /
        ((Fintype.card A1 : ℝ) * (Fintype.card B1 : ℝ)) ≤ 1 / (4 * ((r' + 1 : ℕ) : ℝ)) := by
      have h0card : (Finset.univ.filter fun p : A1 × B1 => subMatrix M A1 B1 p.1 p.2 = false).card =
          (Finset.univ.filter fun p : X' × Y' => Contains Rab p.1 p.2 ∧ N p.1 p.2 = false).card := by
        refine Finset.card_bij
          (fun (p : A1 × B1) _ => (⟨p.1.1, hA1_sub p.1.2⟩, ⟨p.2.1, hB1_sub p.2.2⟩)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have hp1 : ⟨p.1.1, hA1_sub p.1.2⟩ ∈ Rab.1 := by
            have := p.1.2; rw [Finset.mem_image] at this
            obtain ⟨a, ha, heq⟩ := this
            convert ha using 1; exact Subtype.ext heq.symm
          have hp2 : ⟨p.2.1, hB1_sub p.2.2⟩ ∈ Rab.2 := by
            have := p.2.2; rw [Finset.mem_image] at this
            obtain ⟨b, hb, heq⟩ := this
            convert hb using 1; exact Subtype.ext heq.symm
          exact ⟨⟨hp1, hp2⟩, hp⟩
        · intro p₁ _ p₂ _ h
          exact Prod.ext (Subtype.ext (congrArg (fun q : X' × Y' => q.1.1) h))
            (Subtype.ext (congrArg (fun q : X' × Y' => q.2.1) h))
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(⟨q.1.1, Finset.mem_image_of_mem _ hq.1.1⟩, ⟨q.2.1, Finset.mem_image_of_mem _ hq.1.2⟩), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩
      rw [h0card]
      simp only [Fintype.card_coe, hA1_card, hB1_card]
      have hcard_pos : (0 : ℝ) < (Rab.1.card : ℝ) * (Rab.2.card : ℝ) := by exact_mod_cast hAB_pos
      rw [div_le_div_iff₀ hcard_pos (by positivity)]
      have hV_def : ((Finset.univ.filter fun p : X' × Y' => Contains Rab p.1 p.2 ∧ N p.1 p.2 = false).card : ℝ) =
          V Rab * tot := by dsimp [V]; field_simp [htot_pos.ne']
      have hUV_def : (Rab.1.card : ℝ) * (Rab.2.card : ℝ) = (U Rab + V Rab) * tot := by
        rw [hUV_eq]; field_simp [htot_pos.ne']
      rw [hV_def, hUV_def]
      change V Rab * tot * (4 * R) ≤ 1 * ((U Rab + V Rab) * tot)
      nlinarith
    obtain ⟨A2', B2', hA2ne', hB2ne', hmono2', harea2'⟩ :=
      minority_density_rank_cleanup (subMatrix M A1 B1) r' (subMatrix_rank_le_full M A1 B1) (Or.inr h0dens)
    obtain ⟨hA2sub, hB2sub, hA2ne, hB2ne, hmono2, hA2c, hB2c⟩ :=
      lift_mono_rect M A1 B1 A2' B2' hA2ne' hB2ne' hmono2'
    refine ⟨A2'.image Subtype.val, B2'.image Subtype.val,
      hA2sub.trans hA1_sub, hB2sub.trans hB1_sub, hA2ne, hB2ne, hmono2, ?_⟩
    rw [hA2c, hB2c]
    simp only [Fintype.card_coe, hA1_card, hB1_card] at harea2'
    have : β / (32 * R) * (X'.card : ℝ) * (Y'.card : ℝ) = (β / (8 * R) * tot) / 4 := by
      dsimp [tot]; ring
    linarith

private lemma hereditary_rectangles_continuous_zero {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {d : ℕ} {a b : ℝ} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hfac : HasThresholdFactorization M d a b u v)
    (hr1 : 1 ≤ (boolMatrix M).rank) (ha_zero : a = 0) :
    let r' : ℕ := (boolMatrix M).rank
    let R : ℝ := (r' + 1 : ℕ)
    HasHereditaryMonoRect M (b / (4 * R * (d : ℝ))) := by
  classical
  dsimp only
  obtain ⟨hd, ha0, hab, hbd, hu, hv, hM1, hM0⟩ := hfac
  set r' : ℕ := (boolMatrix M).rank
  set R : ℝ := ((r' + 1 : ℕ) : ℝ)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb_pos : 0 < b := lt_of_le_of_lt ha0 hab
  have hR_ge2 : (2 : ℝ) ≤ R := by
    dsimp only [R]; have : 2 ≤ r' + 1 := by omega
    exact_mod_cast this
  have hR_pos : 0 < R := by linarith
  intro X' Y' hXne hYne
  have : Nonempty X' := ⟨⟨hXne.choose, hXne.choose_spec⟩⟩
  have : Nonempty Y' := ⟨⟨hYne.choose, hYne.choose_spec⟩⟩
  set N := subMatrix M X' Y'
  set tot : ℝ := (X'.card : ℝ) * (Y'.card : ℝ)
  have htot_pos : 0 < tot := by
    have h1 : (0 : ℝ) < X'.card := by exact_mod_cast hXne.card_pos
    have h2 : (0 : ℝ) < Y'.card := by exact_mod_cast hYne.card_pos
    positivity
  set onesCard : ℕ := (Finset.univ.filter fun p : X' × Y' => N p.1 p.2 = true).card
  set δ : ℝ := (onesCard : ℝ) / tot
  by_cases hlow : δ ≤ 1 / (4 * R)
  · have hdens : ((Finset.univ.filter fun p : X' × Y' => N p.1 p.2 = true).card : ℝ) /
        ((Fintype.card X' : ℝ) * (Fintype.card Y' : ℝ)) ≤ 1 / (4 * ((r' + 1 : ℕ) : ℝ)) := by
      simpa [Fintype.card_coe, tot, R, δ, onesCard] using hlow
    obtain ⟨A', B', hAne', hBne', hmono', harea'⟩ :=
      minority_density_rank_cleanup N r' (subMatrix_rank_le_full M X' Y') (Or.inl hdens)
    obtain ⟨hAX, hBY, hAne, hBne, hmono, hAc, hBc⟩ := lift_mono_rect M X' Y' A' B' hAne' hBne' hmono'
    refine ⟨A'.image Subtype.val, B'.image Subtype.val, hAX, hBY, hAne, hBne, hmono, ?_⟩
    rw [hAc, hBc]
    have hgam_le : b / (4 * R * (d : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    simp only [Fintype.card_coe] at harea'
    nlinarith
  · push Not at hlow
    let u' : X' → Fin d → ℝ := fun x i => u x.1 i
    let v' : Y' → Fin d → ℝ := fun y i => v y.1 i
    let P := repeatLaw (continuousCoordLaw hd u' v' (fun x => hu x.1) (fun y => hv y.1)) 1
    let U (Rab : Rectangle X' Y') : ℝ :=
      ((Finset.univ.filter fun p : X' × Y' => Contains Rab p.1 p.2 ∧ N p.1 p.2 = true).card : ℝ) / tot
    have hEU : ∑ Rab : Rectangle X' Y', P.pmf Rab * U Rab =
        (∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = true), acceptance P p.1 p.2) / tot := by
      have h1 (Rab : Rectangle X' Y') :
          U Rab = (∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = true),
            if Contains Rab p.1 p.2 then (1 : ℝ) else 0) / tot := by
        unfold U
        congr 1
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp [and_comm]
      simp_rw [h1, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
    have hEU_lb : b / (4 * R * (d : ℝ)) ≤ ∑ Rab : Rectangle X' Y', P.pmf Rab * U Rab := by
      rw [hEU]
      have hsum : (onesCard : ℝ) * (b / (d : ℝ)) ≤
          ∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = true), acceptance P p.1 p.2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        have hNp : M p.1.1 p.2.1 = true := (Finset.mem_filter.mp hp).2
        rw [continuousSampler_acceptance, pow_one]
        exact div_le_div_of_nonneg_right (hM1 p.1.1 p.2.1 hNp) hdR.le
      have h1 : (b / (d : ℝ)) * δ ≤ (∑ p ∈ Finset.univ.filter (fun p : X' × Y' => N p.1 p.2 = true), acceptance P p.1 p.2) / tot := by
        calc (b / (d : ℝ)) * δ = ((onesCard : ℝ) * (b / (d : ℝ))) / tot := by dsimp [δ]; ring
          _ ≤ _ := div_le_div_of_nonneg_right hsum htot_pos.le
      have h2 : (b / (d : ℝ)) * (1 / (4 * R)) ≤ (b / (d : ℝ)) * δ :=
        mul_le_mul_of_nonneg_left hlow.le (by positivity)
      have h3 : (b / (d : ℝ)) * (1 / (4 * R)) = b / (4 * R * (d : ℝ)) := by ring
      linarith
    obtain ⟨Rab, hPpos, hU_ge⟩ := exists_pos_ge_of_expectation_ge P U (b / (4 * R * (d : ℝ))) hEU_lb
    have h1mono : IsMonochromatic N Rab.1 Rab.2 := by
      refine ⟨true, fun x hx y hy => ?_⟩
      by_contra hne
      have hfalse : N x y = false := by cases h : N x y <;> simp_all
      have hacc0 : acceptance P x y = 0 := by
        rw [continuousSampler_acceptance, pow_one]
        have hle := hM0 x.1 y.1 hfalse
        rw [ha_zero] at hle
        have hge : 0 ≤ ∑ i : Fin d, u' x i * v' y i :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hu x.1 i).1 (hv y.1 i).1
        rw [le_antisymm hle hge, zero_div]
      have hle_sum : P.pmf Rab * 1 ≤ acceptance P x y := by
        unfold acceptance eventProb
        have hterm : P.pmf Rab * 1 = P.pmf Rab * (if Contains Rab x y then 1 else 0) := by
          simp [Contains, hx, hy]
        rw [hterm]
        exact Finset.single_le_sum (fun R' _ => mul_nonneg (P.nonneg R') (by split_ifs <;> norm_num))
          (Finset.mem_univ Rab)
      linarith
    have hcard_ge : b / (4 * R * (d : ℝ)) * tot ≤ (Rab.1.card : ℝ) * (Rab.2.card : ℝ) := by
      have hU_le : U Rab ≤ ((Rab.1.card : ℝ) * (Rab.2.card : ℝ)) / tot := by
        dsimp [U]
        apply div_le_div_of_nonneg_right _ htot_pos.le
        have hsub : (Finset.univ.filter fun p : X' × Y' => Contains Rab p.1 p.2 ∧ N p.1 p.2 = true) ⊆
            Rab.1 ×ˢ Rab.2 := by
          intro p hp
          exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2.1
        have := Finset.card_le_card hsub
        rw [Finset.card_product] at this
        exact_mod_cast this
      exact (le_div_iff₀ htot_pos).mp (hU_ge.trans hU_le)
    have hAB_pos : 0 < Rab.1.card * Rab.2.card := by
      have hpos : (0 : ℝ) < (Rab.1.card : ℝ) * (Rab.2.card : ℝ) := lt_of_lt_of_le (by positivity) hcard_ge
      exact_mod_cast hpos
    have hAne' : Rab.1.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hAB_pos)
    have hBne' : Rab.2.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hAB_pos)
    obtain ⟨hAX, hBY, hAne, hBne, hmono, hAc, hBc⟩ := lift_mono_rect M X' Y' Rab.1 Rab.2 hAne' hBne' h1mono
    refine ⟨Rab.1.image Subtype.val, Rab.2.image Subtype.val, hAX, hBY, hAne, hBne, hmono, ?_⟩
    rw [hAc, hBc]
    simpa [tot, mul_assoc] using hcard_ge

/-- Lemma 2 (Hereditary Rectangles via Continuous Sampling):
every nonempty submatrix of `M` contains a monochromatic rectangle of relative area `≥ γ`,
with `γ = β / (32 R)` when `a > 0` and `γ = b / (4 R d)` when `a = 0`. -/
theorem hereditary_rectangles_continuous {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {d : ℕ} {a b : ℝ} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hfac : HasThresholdFactorization M d a b u v)
    (hr1 : 1 ≤ (boolMatrix M).rank) :
    let r' : ℕ := (boolMatrix M).rank
    let R : ℝ := (r' + 1 : ℕ)
    let g : ℝ := b - a
    let s_tot : ℕ := ⌈(b / g) * Real.log (32 * R ^ 2)⌉₊
    let β : ℝ := (b / (d : ℝ)) ^ s_tot
    (0 < a → HasHereditaryMonoRect M (β / (32 * R))) ∧
    (a = 0 → HasHereditaryMonoRect M (b / (4 * R * (d : ℝ)))) :=
  ⟨hereditary_rectangles_continuous_pos M hfac hr1,
   hereditary_rectangles_continuous_zero M hfac hr1⟩

/-! ### Theorem 2: Continuous `[0, 1]^d` Nonnegative-Threshold Communication Bound -/

/-- Auxiliary: `Nat.log 2 (r - 1) + 1 ≤ 2 * log2 (r + 2)` for `r ≥ 2`. -/
private lemma nat_log_pred_succ_le {r : ℕ} (hr : 2 ≤ r) :
    ((Nat.log 2 (r - 1) + 1 : ℕ) : ℝ) ≤ 2 * log2 ((r : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pow : (2 : ℝ) ^ (Nat.log 2 (r - 1)) ≤ (r : ℝ) + 2 := by
    have h1 : 2 ^ Nat.log 2 (r - 1) ≤ r - 1 := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ Nat.log 2 (r - 1) ≤ r + 2 := by omega
    exact_mod_cast h2
  have hle : (Nat.log 2 (r - 1) : ℝ) ≤ log2 ((r : ℝ) + 2) := by
    unfold log2
    rw [le_div_iff₀ hlog2]
    have hln := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow] at hln
    exact hln
  have hlog_ge1 : 1 ≤ log2 ((r : ℝ) + 2) := by
    unfold log2
    rw [one_le_div hlog2]
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact Real.log_le_log (by norm_num) (by linarith)
  push_cast
  linarith

/-- Theorem 2 (Deterministic Communication for Continuous Nonnegative-Threshold Matrices):
in either orientation, `D(M) = O((1 + (b/g) log₂(d/b)) log₂²(r + 2))`, and at `a = 0`,
`D(M) = O((log₂(d/b + 2) + log₂(r + 2)) log₂(r + 2))`. -/
theorem continuous_threshold_detCommCost :
    ∃ (C_gen C_zero : ℝ), 0 < C_gen ∧ 0 < C_zero ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
        (M : X → Y → Bool) (d : ℕ) (a b : ℝ) (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ),
        (HasThresholdFactorization M d a b u v ∨
          HasThresholdFactorization (fun x y => !(M x y)) d a b u v) →
        let r : ℕ := (boolMatrix M).rank
        let g : ℝ := b - a
        ((detCommCost M : ℝ) ≤ C_gen * (1 + (b / g) * log2 ((d : ℝ) / b)) * (log2 ((r : ℝ) + 2)) ^ 2) ∧
        (a = 0 → (detCommCost M : ℝ) ≤ C_zero * (log2 ((d : ℝ) / b + 2) + log2 ((r : ℝ) + 2)) * log2 ((r : ℝ) + 2)) := by
  -- Use explicit clean constants C_gen = 400, C_zero = 100
  refine ⟨400, 100, by norm_num, by norm_num, ?_⟩
  intro X Y _ _ _ _ M d a b u v horient
  dsimp only
  set r : ℕ := (boolMatrix M).rank
  set g : ℝ := b - a
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogr_ge1 : 1 ≤ log2 ((r : ℝ) + 2) := by
    unfold log2
    rw [one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  -- Reduce to positive orientation Mtilde with D(Mtilde) = D(M) and rank r' ≤ r + 1
  suffices hpos : ∀ (M' : X → Y → Bool),
      HasThresholdFactorization M' d a b u v →
      (boolMatrix M').rank ≤ r + 1 →
      ((detCommCost M' : ℝ) ≤ 400 * (1 + (b / g) * log2 ((d : ℝ) / b)) * (log2 ((r : ℝ) + 2)) ^ 2) ∧
      (a = 0 → (detCommCost M' : ℝ) ≤ 100 * (log2 ((d : ℝ) / b + 2) + log2 ((r : ℝ) + 2)) * log2 ((r : ℝ) + 2)) by
    rcases horient with h1 | h2
    · exact hpos M h1 (Nat.le_succ r)
    · have h := hpos (fun x y => !(M x y)) h2 (rank_complement_le M)
      rw [detCommCost_neg] at h
      exact h
  intro M' hfac hr'_le
  have ⟨hd, ha0, hab, hbd, _, _, _, _⟩ := hfac
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb_pos : 0 < b := lt_of_le_of_lt ha0 hab
  have hg_pos : 0 < g := sub_pos.mpr hab
  have hdb_ge1 : 1 ≤ (d : ℝ) / b := (one_le_div hb_pos).mpr hbd
  have hlogdb_nn : 0 ≤ log2 ((d : ℝ) / b) := div_nonneg (Real.log_nonneg hdb_ge1) hlog2.le
  have hlogdb2_ge1 : 1 ≤ log2 ((d : ℝ) / b + 2) := by
    unfold log2; rw [one_le_div hlog2]; exact Real.log_le_log (by norm_num) (by linarith)
  set r' : ℕ := (boolMatrix M').rank
  by_cases hr'1 : r' ≤ 1
  · -- Degenerate case r' ≤ 1: D(M') ≤ 2
    have hD2 : (detCommCost M' : ℝ) ≤ 2 := by exact_mod_cast detCommCost_rank_le_one M' hr'1
    constructor
    · have h1 : (1 : ℝ) ≤ 1 + (b / g) * log2 ((d : ℝ) / b) := by
        have : 0 ≤ (b / g) * log2 ((d : ℝ) / b) := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ (log2 ((r : ℝ) + 2)) ^ 2 := by nlinarith
      nlinarith
    · intro _
      nlinarith
  · -- Main case r' ≥ 2
    have hr'2 : 2 ≤ r' := by omega
    set R : ℝ := ((r' + 1 : ℕ) : ℝ)
    have hR_ge3 : (3 : ℝ) ≤ R := by
      dsimp only [R]; have : 3 ≤ r' + 1 := by omega
      exact_mod_cast this
    have hR_pos : 0 < R := by linarith
    have hR_le : R ≤ (r : ℝ) + 2 := by
      dsimp only [R]; have : r' + 1 ≤ r + 2 := by omega
      exact_mod_cast this
    have hlogR_le : log2 R ≤ log2 ((r : ℝ) + 2) := by
      unfold log2
      exact div_le_div_of_nonneg_right (Real.log_le_log hR_pos hR_le) hlog2.le
    have hlogr'_le : log2 ((r' : ℝ) + 2) ≤ 2 * log2 ((r : ℝ) + 2) := by
      unfold log2
      have hle : (r' : ℝ) + 2 ≤ ((r : ℝ) + 2) ^ 2 := by
        have h1 : (r' : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hr'_le
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hln := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at hln
      push_cast at hln
      have hdiv := div_le_div_of_nonneg_right hln hlog2.le
      rw [mul_div_assoc] at hdiv
      exact hdiv
    have hrounds : ((Nat.log 2 (r' - 1) + 1 : ℕ) : ℝ) ≤ 4 * log2 ((r : ℝ) + 2) := by
      have h1 := nat_log_pred_succ_le hr'2
      linarith [h1, hlogr'_le]
    -- Helper: from HasHereditaryMonoRect M' γ, bound D(M') in terms of log2(1/γ)
    have hNW_bound (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : HasHereditaryMonoRect M' γ) :
        (detCommCost M' : ℝ) ≤
          4 * log2 ((r : ℝ) + 2) * (2 * (log2 (1 / γ) + log2 ((r : ℝ) + 2) + 3) + 1) + 2 := by
      have hnw := nisan_wigderson_hereditary_reduction M' hγ hγ1 hr'2 hh
      have hnwR : (detCommCost M' : ℝ) ≤
          ((Nat.log 2 (r' - 1) + 1 : ℕ) : ℝ) *
            (2 * (⌈log2 (2 * (r' : ℝ) * Real.log 2 / γ + 2)⌉₊ : ℝ) + 1) + 2 := by
        exact_mod_cast hnw
      have harg_le : 2 * (r' : ℝ) * Real.log 2 / γ + 2 ≤ 4 * ((r : ℝ) + 2) / γ := by
        have h1 : (r' : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hr'_le
        have h2 : 2 ≤ 2 / γ := by rw [le_div_iff₀ hγ]; linarith
        have h3 : 2 * (r' : ℝ) * Real.log 2 / γ ≤ 2 * ((r : ℝ) + 1) / γ := by
          apply div_le_div_of_nonneg_right _ hγ.le
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
        have h4 : 2 * ((r : ℝ) + 1) / γ + 2 / γ = (2 * (r : ℝ) + 4) / γ := by ring
        have h5 : (2 * (r : ℝ) + 4) / γ ≤ 4 * ((r : ℝ) + 2) / γ := by
          apply div_le_div_of_nonneg_right _ hγ.le; linarith [Nat.cast_nonneg (α := ℝ) r]
        linarith
      have hlog_arg : log2 (2 * (r' : ℝ) * Real.log 2 / γ + 2) ≤
          log2 (1 / γ) + log2 ((r : ℝ) + 2) + 2 := by
        unfold log2
        have hln : Real.log (2 * (r' : ℝ) * Real.log 2 / γ + 2) ≤
            Real.log (4 * ((r : ℝ) + 2) / γ) :=
          Real.log_le_log (by positivity) harg_le
        have hsplit : Real.log (4 * ((r : ℝ) + 2) / γ) =
            Real.log 4 + Real.log ((r : ℝ) + 2) + Real.log (1 / γ) := by
          rw [show 4 * ((r : ℝ) + 2) / γ = 4 * ((r : ℝ) + 2) * (1 / γ) by ring]
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity)]
        have hlog4 : Real.log 4 / Real.log 2 = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
          push_cast; field_simp [hlog2.ne']
        have hdiv := div_le_div_of_nonneg_right hln hlog2.le
        rw [hsplit, add_div, add_div, hlog4] at hdiv
        linarith
      have hceil : (⌈log2 (2 * (r' : ℝ) * Real.log 2 / γ + 2)⌉₊ : ℝ) ≤
          log2 (1 / γ) + log2 ((r : ℝ) + 2) + 3 := by
        have hnn : 0 ≤ log2 (2 * (r' : ℝ) * Real.log 2 / γ + 2) := by
          unfold log2
          exact div_nonneg (Real.log_nonneg (by linarith [show 0 ≤ 2 * (r' : ℝ) * Real.log 2 / γ by positivity])) hlog2.le
        have hlt := Nat.ceil_lt_add_one hnn
        linarith
      have hlog_inv_nn : 0 ≤ log2 (1 / γ) := by
        unfold log2
        exact div_nonneg (Real.log_nonneg ((one_le_div hγ).mpr hγ1)) hlog2.le
      have h2k_nn : 0 ≤ 2 * (⌈log2 (2 * (r' : ℝ) * Real.log 2 / γ + 2)⌉₊ : ℝ) + 1 := by positivity
      calc (detCommCost M' : ℝ)
          ≤ ((Nat.log 2 (r' - 1) + 1 : ℕ) : ℝ) *
              (2 * (⌈log2 (2 * (r' : ℝ) * Real.log 2 / γ + 2)⌉₊ : ℝ) + 1) + 2 := hnwR
        _ ≤ 4 * log2 ((r : ℝ) + 2) *
              (2 * (log2 (1 / γ) + log2 ((r : ℝ) + 2) + 3) + 1) + 2 := by
            have h1 := mul_le_mul hrounds (show 2 * (⌈log2 (2 * (r' : ℝ) * Real.log 2 / γ + 2)⌉₊ : ℝ) + 1 ≤
                2 * (log2 (1 / γ) + log2 ((r : ℝ) + 2) + 3) + 1 by linarith) h2k_nn (by positivity)
            linarith
    -- First prove the a = 0 bound (also used for the general bound at a = 0)
    have ha0_bound : a = 0 →
        (detCommCost M' : ℝ) ≤ 100 * (log2 ((d : ℝ) / b + 2) + log2 ((r : ℝ) + 2)) * log2 ((r : ℝ) + 2) := by
      intro haz
      have hh := (hereditary_rectangles_continuous M' hfac (by omega)).2 haz
      set γ := b / (4 * R * (d : ℝ))
      have hγ : 0 < γ := by positivity
      have hγ1 : γ ≤ 1 := by
        dsimp [γ]; rw [div_le_one (by positivity)]; nlinarith
      have hnw := hNW_bound γ hγ hγ1 hh
      have hlog_inv : log2 (1 / γ) ≤ log2 ((d : ℝ) / b + 2) + log2 ((r : ℝ) + 2) + 2 := by
        unfold log2
        have hinv : 1 / γ = 4 * R * ((d : ℝ) / b) := by dsimp [γ]; field_simp [hb_pos.ne', hdR.ne', hR_pos.ne']
        rw [hinv, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hR_pos.ne']
        have hlog4 : Real.log 4 / Real.log 2 = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
          push_cast; field_simp [hlog2.ne']
        have hdb_le : Real.log ((d : ℝ) / b) ≤ Real.log ((d : ℝ) / b + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        have hR_ln : Real.log R ≤ Real.log ((r : ℝ) + 2) := Real.log_le_log hR_pos hR_le
        rw [add_div, add_div, hlog4]
        have h1 := div_le_div_of_nonneg_right hdb_le hlog2.le
        have h2 := div_le_div_of_nonneg_right hR_ln hlog2.le
        linarith
      have hbr : 2 * (log2 (1 / γ) + log2 ((r : ℝ) + 2) + 3) + 1 ≤
          20 * (log2 ((d : ℝ) / b + 2) + log2 ((r : ℝ) + 2)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hbr (show 0 ≤ 4 * log2 ((r : ℝ) + 2) by linarith)
      have h2le : 2 ≤ 20 * (log2 ((d : ℝ) / b + 2) + log2 ((r : ℝ) + 2)) * log2 ((r : ℝ) + 2) := by
        have h1 : (2 : ℝ) ≤ log2 ((d : ℝ) / b + 2) + log2 ((r : ℝ) + 2) := by linarith
        have h2 := mul_le_mul h1 hlogr_ge1 (by norm_num) (by linarith)
        linarith
      linarith [hnw, hmul, h2le]
    refine ⟨?_, ha0_bound⟩
    -- General bound: split on a = 0 vs a > 0
    by_cases haz : a = 0
    · have h0 := ha0_bound haz
      have hbg : b / g = 1 := by dsimp [g]; rw [haz, sub_zero, div_self hb_pos.ne']
      have hlog_db2_le : log2 ((d : ℝ) / b + 2) ≤ log2 ((d : ℝ) / b) + 2 := by
        unfold log2
        have hle : (d : ℝ) / b + 2 ≤ 4 * ((d : ℝ) / b) := by linarith
        have hln := Real.log_le_log (by positivity) hle
        rw [Real.log_mul (by norm_num) (by positivity)] at hln
        have hlog4 : Real.log 4 / Real.log 2 = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
          push_cast; field_simp [hlog2.ne']
        have hdiv := div_le_div_of_nonneg_right hln hlog2.le
        rw [add_div, hlog4] at hdiv
        linarith
      rw [hbg, one_mul]
      have h1 : log2 ((d : ℝ) / b + 2) + log2 ((r : ℝ) + 2) ≤
          4 * (1 + log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) := by
        have ha1 : 2 + log2 ((d : ℝ) / b) ≤ 2 * (1 + log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) := by
          have := mul_le_mul_of_nonneg_left hlogr_ge1 (show 0 ≤ 2 * (1 + log2 ((d : ℝ) / b)) by linarith)
          linarith
        have ha2 : log2 ((r : ℝ) + 2) ≤ 2 * (1 + log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 + log2 ((d : ℝ) / b)) by linarith)
            (show 0 ≤ log2 ((r : ℝ) + 2) by linarith)
          linarith
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ log2 ((r : ℝ) + 2) by linarith)
      have h3 : 4 * (1 + log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) * log2 ((r : ℝ) + 2) =
          4 * (1 + log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) ^ 2 := by ring
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haz)
      have hh := (hereditary_rectangles_continuous M' hfac (by omega)).1 ha_pos
      set s_tot : ℕ := ⌈(b / g) * Real.log (32 * R ^ 2)⌉₊
      set β : ℝ := (b / (d : ℝ)) ^ s_tot
      set γ := β / (32 * R)
      have hβ_pos : 0 < β := pow_pos (div_pos hb_pos hdR) _
      have hβ_le1 : β ≤ 1 := pow_le_one₀ (div_nonneg hb_pos.le hdR.le) ((div_le_one hdR).mpr hbd)
      have hγ : 0 < γ := by positivity
      have hγ1 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one (by positivity)]; linarith
      have hnw := hNW_bound γ hγ hγ1 hh
      -- Bound s_tot ≤ 8 * (b / g) * log2 (r + 2)
      have hbg_ge1 : 1 ≤ b / g := (one_le_div hg_pos).mpr (by dsimp [g]; linarith)
      have hlog32R2 : Real.log (32 * R ^ 2) ≤ 7 * log2 ((r : ℝ) + 2) := by
        have hsplit : Real.log (32 * R ^ 2) = Real.log 32 + 2 * Real.log R := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        have hlog32 : Real.log 32 / Real.log 2 = 5 := by
          rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
          push_cast; field_simp [hlog2.ne']
        have hlog32_le : Real.log 32 ≤ 5 := by
          have : Real.log 32 = 5 * Real.log 2 := by rw [← hlog32]; field_simp [hlog2.ne']
          linarith
        have hlogR_le_ln : Real.log R ≤ log2 ((r : ℝ) + 2) := by
          have h1 : Real.log R = log2 R * Real.log 2 := by unfold log2; field_simp [hlog2.ne']
          have hlogR_nn : 0 ≤ log2 R := by unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
          have h2 := mul_le_mul_of_nonneg_left hlog2_le1 hlogR_nn
          linarith
        linarith
      have hstot_le : (s_tot : ℝ) ≤ 8 * (b / g) * log2 ((r : ℝ) + 2) := by
        have hnn : 0 ≤ (b / g) * Real.log (32 * R ^ 2) := by
          have h32 : 1 ≤ 32 * R ^ 2 := by
            have : 1 ≤ R ^ 2 := one_le_pow₀ (by linarith)
            linarith
          exact mul_nonneg (by positivity) (Real.log_nonneg h32)
        have hlt := Nat.ceil_lt_add_one hnn
        have h1 : (b / g) * Real.log (32 * R ^ 2) ≤ 7 * (b / g) * log2 ((r : ℝ) + 2) := by
          have := mul_le_mul_of_nonneg_left hlog32R2 (by positivity : 0 ≤ b / g)
          linarith
        have h2 : (1 : ℝ) ≤ (b / g) * log2 ((r : ℝ) + 2) := by
          have := mul_le_mul hbg_ge1 hlogr_ge1 (by norm_num) (by linarith)
          linarith
        linarith
      have hlog_inv : log2 (1 / γ) ≤ (5 + log2 ((r : ℝ) + 2)) + 8 * (b / g) * log2 ((d : ℝ) / b) * log2 ((r : ℝ) + 2) := by
        have hinv : 1 / γ = 32 * R * ((d : ℝ) / b) ^ s_tot := by
          dsimp [γ, β]
          rw [div_pow, div_div, mul_comm (32 * R)]
          field_simp [hb_pos.ne', hdR.ne', hR_pos.ne']
          rw [← mul_pow, mul_div_cancel₀ _ hb_pos.ne']
        have hlog32 : Real.log 32 / Real.log 2 = 5 := by
          rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
          push_cast; field_simp [hlog2.ne']
        have heq : log2 (1 / γ) = 5 + log2 R + (s_tot : ℝ) * log2 ((d : ℝ) / b) := by
          unfold log2
          rw [hinv, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) hR_pos.ne', Real.log_pow]
          rw [add_div, add_div, hlog32, mul_div_assoc]
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_right hstot_le hlogdb_nn
        have hring : 8 * (b / g) * log2 ((r : ℝ) + 2) * log2 ((d : ℝ) / b) =
            8 * (b / g) * log2 ((d : ℝ) / b) * log2 ((r : ℝ) + 2) := by ring
        linarith
      -- Assemble final bound: D(M') ≤ 400 * (1 + (b/g) log2(d/b)) * (log2(r+2))^2
      have hterm_nn : 0 ≤ (b / g) * log2 ((d : ℝ) / b) := by positivity
      have hbracket : 2 * (log2 (1 / γ) + log2 ((r : ℝ) + 2) + 3) + 1 ≤
          25 * (1 + (b / g) * log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) := by
        have h1 : 25 * (1 + (b / g) * log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) =
            25 * log2 ((r : ℝ) + 2) + 25 * ((b / g) * log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) := by ring
        have h2 : 0 ≤ ((b / g) * log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbracket (show 0 ≤ 4 * log2 ((r : ℝ) + 2) by linarith)
      have hsq : 4 * log2 ((r : ℝ) + 2) * (25 * (1 + (b / g) * log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2)) =
          100 * (1 + (b / g) * log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) ^ 2 := by ring
      have h2le : (2 : ℝ) ≤ 300 * (1 + (b / g) * log2 ((d : ℝ) / b)) * log2 ((r : ℝ) + 2) ^ 2 := by
        have hsq1 : (1 : ℝ) ≤ log2 ((r : ℝ) + 2) ^ 2 := one_le_pow₀ hlogr_ge1
        have h1 := mul_le_mul (show (1 : ℝ) ≤ 1 + (b / g) * log2 ((d : ℝ) / b) by linarith) hsq1 (by norm_num) (by linarith)
        linarith
      linarith [hnw, hmul, hsq, h2le]

/-! ### Corollary 1: Recovery of the Nonnegative-Rank Communication Bound -/

/-- A nonnegative factorization `M = U Vᵀ` of inner dimension `d`. -/
def HasNonnegFactorization {X Y : Type*} (M : X → Y → Bool) (d : ℕ)
    (U : X → Fin d → ℝ) (V : Y → Fin d → ℝ) : Prop :=
  (∀ x i, 0 ≤ U x i) ∧ (∀ y i, 0 ≤ V y i) ∧
    (∀ x y, boolEntry (M x y) = ∑ i : Fin d, U x i * V y i)

/-- Corollary 1 (Recovery of the Nonnegative-Rank Communication Bound):
if `M` has nonnegative factorization of dimension `d`, then
`D(M) = O(log₂(d + 2) * log₂(rank(M) + 2))`. -/
theorem nonnegative_rank_detCommCost :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
        (M : X → Y → Bool) (d : ℕ) (U : X → Fin d → ℝ) (V : Y → Fin d → ℝ),
        HasNonnegFactorization M d U V →
        (detCommCost M : ℝ) ≤ C * log2 ((d : ℝ) + 2) * log2 (((boolMatrix M).rank : ℝ) + 2) := by
  obtain ⟨_, C_zero, _, hC0_pos, hthm2⟩ := continuous_threshold_detCommCost
  refine ⟨2 * C_zero, by positivity, ?_⟩
  intro X Y _ _ _ _ M d U V hnn
  classical
  obtain ⟨hU_nn, hV_nn, hM_eq⟩ := hnn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogd_ge1 : 1 ≤ log2 ((d : ℝ) + 2) := by
    unfold log2; rw [one_le_div hlog2]; exact Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hlogr_ge1 : 1 ≤ log2 (((boolMatrix M).rank : ℝ) + 2) := by
    unfold log2; rw [one_le_div hlog2]; exact Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (boolMatrix M).rank])
  by_cases hM0 : (boolMatrix M).rank = 0
  · rw [detCommCost_rank_zero M hM0, Nat.cast_zero]
    positivity
  · -- rank(M) ≥ 1, so d ≥ rank(M) ≥ 1 and X, Y are nonempty
    have hrank_le_d : (boolMatrix M).rank ≤ d := by
      let Um : Matrix X (Fin d) ℝ := fun x i => U x i
      let Vm : Matrix (Fin d) Y ℝ := fun i y => V y i
      have hmul : boolMatrix M = Um * Vm := by
        ext x y; rw [Matrix.mul_apply]; simp only [boolMatrix, Um, Vm, hM_eq x y]
      rw [hmul]
      exact (Matrix.rank_mul_le_left Um Vm).trans (by simpa using Matrix.rank_le_card_width Um)
    have hd_pos : 0 < d := by omega
    -- Column-preserving [0, 1]^d rescaling
    have hXne : Nonempty X := by
      by_contra hne
      have : (boolMatrix M).rank = 0 := by
        have hle := Matrix.rank_le_card_height (boolMatrix M)
        have h0 : Fintype.card X = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
        omega
      exact hM0 this
    have hYne : Nonempty Y := by
      by_contra hne
      have : (boolMatrix M).rank = 0 := by
        have hle := Matrix.rank_le_card_width (boolMatrix M)
        have h0 : Fintype.card Y = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
        omega
      exact hM0 this
    let α (i : Fin d) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : X => U x i)
    let β (i : Fin d) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y => V y i)
    have hα_att (i : Fin d) : ∃ x : X, U x i = α i := by
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : X => U x i)
      exact ⟨x, hx.symm⟩
    have hβ_att (i : Fin d) : ∃ y : Y, V y i = β i := by
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y : Y => V y i)
      exact ⟨y, hy.symm⟩
    have hU_le_α (x : X) (i : Fin d) : U x i ≤ α i :=
      Finset.le_sup' (fun x : X => U x i) (Finset.mem_univ x)
    have hV_le_β (y : Y) (i : Fin d) : V y i ≤ β i :=
      Finset.le_sup' (fun y : Y => V y i) (Finset.mem_univ y)
    have hαβ_le1 (i : Fin d) : α i * β i ≤ 1 := by
      obtain ⟨xi, hxi⟩ := hα_att i
      obtain ⟨yi, hyi⟩ := hβ_att i
      have hterm : U xi i * V yi i ≤ ∑ j : Fin d, U xi j * V yi j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hU_nn xi j) (hV_nn yi j)) (Finset.mem_univ i)
      have hMle1 : boolEntry (M xi yi) ≤ 1 := by cases M xi yi <;> simp [boolEntry]
      rw [← hM_eq xi yi, hxi, hyi] at hterm
      linarith
    let u : X → Fin d → ℝ := fun x i => if α i = 0 ∨ β i = 0 then 0 else U x i / α i
    let v : Y → Fin d → ℝ := fun y i => if α i = 0 ∨ β i = 0 then 0 else α i * V y i
    have hfac : HasThresholdFactorization M d 0 1 u v := by
      refine ⟨hd_pos, le_rfl, by norm_num, by exact_mod_cast hd_pos, ?_, ?_, ?_, ?_⟩
      · intro x i
        dsimp [u]
        split_ifs with hz
        · constructor <;> norm_num
        · push Not at hz
          have hαpos : 0 < α i := lt_of_le_of_ne ((hU_nn x i).trans (hU_le_α x i)) (Ne.symm hz.1)
          exact ⟨div_nonneg (hU_nn x i) hαpos.le, (div_le_one hαpos).mpr (hU_le_α x i)⟩
      · intro y i
        dsimp [v]
        split_ifs with hz
        · constructor <;> norm_num
        · push Not at hz
          have hαnn : 0 ≤ α i := (hU_nn hXne.some i).trans (hU_le_α hXne.some i)
          exact ⟨mul_nonneg hαnn (hV_nn y i),
            (mul_le_mul_of_nonneg_left (hV_le_β y i) hαnn).trans (hαβ_le1 i)⟩
      · intro x y hxy
        have heq : ∑ i : Fin d, u x i * v y i = ∑ i : Fin d, U x i * V y i := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [u, v]
          split_ifs with hz
          · rcases hz with hα0 | hβ0
            · have hU0 : U x i = 0 := le_antisymm (hα0 ▸ hU_le_α x i) (hU_nn x i)
              simp [hU0]
            · have hV0 : V y i = 0 := le_antisymm (hβ0 ▸ hV_le_β y i) (hV_nn y i)
              simp [hV0]
          · push Not at hz
            field_simp [hz.1]
        rw [heq, ← hM_eq x y, hxy]; simp [boolEntry]
      · intro x y hxy
        have heq : ∑ i : Fin d, u x i * v y i = ∑ i : Fin d, U x i * V y i := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [u, v]
          split_ifs with hz
          · rcases hz with hα0 | hβ0
            · have hU0 : U x i = 0 := le_antisymm (hα0 ▸ hU_le_α x i) (hU_nn x i)
              simp [hU0]
            · have hV0 : V y i = 0 := le_antisymm (hβ0 ▸ hV_le_β y i) (hV_nn y i)
              simp [hV0]
          · push Not at hz
            field_simp [hz.1]
        rw [heq, ← hM_eq x y, hxy]; simp [boolEntry]
    have hbound := (hthm2 M d 0 1 u v (Or.inl hfac)).2 rfl
    simp only [div_one] at hbound
    have hlogr_le_d : log2 (((boolMatrix M).rank : ℝ) + 2) ≤ log2 ((d : ℝ) + 2) := by
      unfold log2
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hrank_le_d 2)) hlog2.le
    calc (detCommCost M : ℝ)
        ≤ C_zero * (log2 ((d : ℝ) + 2) + log2 (((boolMatrix M).rank : ℝ) + 2)) *
            log2 (((boolMatrix M).rank : ℝ) + 2) := hbound
      _ ≤ C_zero * (log2 ((d : ℝ) + 2) + log2 ((d : ℝ) + 2)) *
            log2 (((boolMatrix M).rank : ℝ) + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) hC0_pos.le
      _ = 2 * C_zero * log2 ((d : ℝ) + 2) * log2 (((boolMatrix M).rank : ℝ) + 2) := by ring

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers
