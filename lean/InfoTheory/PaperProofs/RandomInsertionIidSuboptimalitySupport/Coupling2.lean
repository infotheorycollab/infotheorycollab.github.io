import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Coupling

/-! # Lemma 3: the total-variation bound and the conditional mutual information bound. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ} {m : ℕ}

theorem post_nonneg {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {β : Type*}
    (F : Ω → Bool) (G : Ω → β) (ω : Ω) : 0 ≤ post μ F G ω :=
  div_nonneg (sum_nonneg fun ω' _ => by split_ifs <;> simp [hμ]) (mass_nonneg hμ G ω)

theorem post_le_one {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {β : Type*}
    (F : Ω → Bool) (G : Ω → β) (ω : Ω) : post μ F G ω ≤ 1 := by
  unfold post
  rcases (mass_nonneg hμ G ω).lt_or_eq with hp | hz
  · rw [div_le_one hp]
    unfold mass
    exact sum_le_sum fun ω' _ => by
      by_cases h1 : F ω' = true ∧ G ω' = G ω
      · rw [if_pos h1, if_pos h1.2]
      · rw [if_neg h1]; split_ifs <;> simp [hμ]
  · rw [← hz, div_zero]; exact zero_le_one


/-- Lemma 3, total-variation form:
`Σ_h P(h|ys) |κ_T(h) - κ_π| ≤ P(no meeting)` (unnormalized). -/
theorem coupling_bound (hp : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 * k ≤ m) (hk1 : 1 ≤ k)
    (x : Fin m → Bool) (ys : List Bool) :
    ∑ h, cls p x ys h * |post (cls p x ys) A1 (tailV x) h - post (cls p x ys) A1 (fun _ => ()) h| ≤
      (∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
        if meets k ω.1 ω.2 then 0 else cls p x ys ω.1 * cls p x ys ω.2) /
      ∑ h, cls p x ys h := by
  set c := cls p x ys with hc
  have hcn : ∀ h, 0 ≤ c h := cls_nonneg hp hp1 x ys
  set Z := ∑ h, c h with hZdef
  set T := tailV x with hTdef
  set mT := mass c T with hmTdef
  set D : (Fin m → Option Bool) → ℝ := fun h => ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
      c ω.1 * c ω.2 * (ind (T ω.1 = T h) * (ind (A1 ω.1 = true) - ind (A1 ω.2 = true)))
  -- Claim A
  have hA : ∀ h, 0 < c h →
      post c A1 T h - post c A1 (fun _ => ()) h = D h / (mT h * Z) := by
    intro h hpos
    have hZ : 0 < Z := hpos.trans_le (single_le_sum (fun h _ => hcn h) (mem_univ h))
    have hmT : 0 < mT h := hpos.trans_le (self_le_mass hcn T h)
    have hmC : mass c (fun _ => ()) h = Z := by unfold mass; simp [Z]
    have eT : post c A1 T h * mT h * Z =
        ∑ a, ∑ b, c a * c b * (ind (T a = T h) * ind (A1 a = true)) := by
      unfold post
      rw [← hmTdef, div_mul_cancel₀ _ hmT.ne', hZdef, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold ind
      by_cases h1 : A1 a = true <;> by_cases h2 : T a = T h <;> simp [h1, h2]
    have eC : post c A1 (fun _ => ()) h * Z * mT h =
        ∑ a, ∑ b, c a * c b * (ind (T a = T h) * ind (A1 b = true)) := by
      unfold post
      rw [hmC, div_mul_cancel₀ _ hZ.ne', hmTdef]
      unfold mass
      rw [mul_comm, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold ind
      by_cases h1 : A1 b = true <;> by_cases h2 : T a = T h <;> simp [h1, h2]
    have eD : D h = (∑ a, ∑ b, c a * c b * (ind (T a = T h) * ind (A1 a = true))) -
        ∑ a, ∑ b, c a * c b * (ind (T a = T h) * ind (A1 b = true)) := by
      simp only [D]
      rw [Fintype.sum_prod_type, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      ring
    rw [eq_div_iff (mul_pos hmT hZ).ne', eD, ← eT, ← eC]
    ring
  -- Claim B/C: |D h| ≤ Σ_{¬meets} c c [T ω.1 = T h]
  have hC : ∀ h, |D h| ≤ ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
      (if meets k ω.1 ω.2 then 0 else c ω.1 * c ω.2 * ind (T ω.1 = T h)) := by
    intro h
    have hsplit : D h = (∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
        if Mev k x ys ω then c ω.1 * c ω.2 *
          (ind (T ω.1 = T h) * (ind (A1 ω.1 = true) - ind (A1 ω.2 = true))) else 0) +
        ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
        if Mev k x ys ω then 0 else c ω.1 * c ω.2 *
          (ind (T ω.1 = T h) * (ind (A1 ω.1 = true) - ind (A1 ω.2 = true))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun ω _ => ?_; split_ifs <;> ring
    have mp := meet_part_zero (p := p) hk hk1 x ys (T h)
    rw [← hc, ← hTdef] at mp
    rw [hsplit, mp, zero_add]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
    by_cases hmv : Mev k x ys ω
    · rw [if_pos hmv, abs_zero]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (hcn _) (hcn _)) (by unfold ind; split_ifs <;> norm_num)
    · rw [if_neg hmv]
      by_cases hmt : meets k ω.1 ω.2
      · -- then one of the two histories is outside the class
        have : c ω.1 * c ω.2 = 0 := by
          by_cases h1 : (out x ω.1).take m = ys
          · by_cases h2 : (out x ω.2).take m = ys
            · exact absurd ⟨hmt, h1, h2⟩ hmv
            · rw [hc, cls_eq_zero_of h2, mul_zero]
          · rw [hc, cls_eq_zero_of h1, zero_mul]
        rw [this, zero_mul, abs_zero, if_pos hmt]
      · rw [if_neg hmt, abs_mul, abs_of_nonneg (mul_nonneg (hcn _) (hcn _)), abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hcn _) (hcn _))
        have e1 : |ind (T ω.1 = T h)| = ind (T ω.1 = T h) := by
          unfold ind; split_ifs <;> norm_num
        have e2 : |ind (A1 ω.1 = true) - ind (A1 ω.2 = true)| ≤ 1 := by
          unfold ind; split_ifs <;> norm_num
        rw [e1]
        calc ind (T ω.1 = T h) * |ind (A1 ω.1 = true) - ind (A1 ω.2 = true)|
            ≤ ind (T ω.1 = T h) * 1 :=
              mul_le_mul_of_nonneg_left e2 (by unfold ind; split_ifs <;> norm_num)
          _ = _ := mul_one _
  -- assemble
  rcases (sum_nonneg fun h (_ : h ∈ univ) => hcn h).lt_or_eq with hZ | hZ
  · have step : ∀ h, c h * |post c A1 T h - post c A1 (fun _ => ()) h| ≤
        c h / (mT h * Z) * ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
          (if meets k ω.1 ω.2 then 0 else c ω.1 * c ω.2 * ind (T ω.1 = T h)) := by
      intro h
      rcases (hcn h).lt_or_eq with hpos | hz
      · rw [hA h hpos, abs_div, abs_of_pos (mul_pos (hpos.trans_le (self_le_mass hcn T h)) hZ),
          mul_div_assoc', div_mul_eq_mul_div]
        rw [div_le_div_iff_of_pos_right (mul_pos (hpos.trans_le (self_le_mass hcn T h)) hZ)]
        exact mul_le_mul_of_nonneg_left (hC h) hpos.le
      · rw [← hz]; simp
    calc ∑ h, c h * |post c A1 T h - post c A1 (fun _ => ()) h|
        ≤ ∑ h, c h / (mT h * Z) * ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
          (if meets k ω.1 ω.2 then 0 else c ω.1 * c ω.2 * ind (T ω.1 = T h)) :=
          sum_le_sum fun h _ => step h
      _ = ∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
          (if meets k ω.1 ω.2 then 0 else c ω.1 * c ω.2) *
            ((∑ h, c h * ind (T h = T ω.1) / mT ω.1) / Z) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun ω _ => ?_
          rw [sum_div, mul_sum]
          refine sum_congr rfl fun h _ => ?_
          by_cases ht : T ω.1 = T h
          · have e : mT h = mT ω.1 := mass_eq_of T ht.symm
            rw [e]; unfold ind; rw [if_pos ht, if_pos ht.symm]
            split_ifs <;> ring
          · unfold ind; rw [if_neg ht, if_neg (show ¬ T h = T ω.1 from fun e => ht e.symm)]
            split_ifs <;> ring
      _ ≤ (∑ ω : (Fin m → Option Bool) × (Fin m → Option Bool),
          if meets k ω.1 ω.2 then 0 else c ω.1 * c ω.2) / Z := by
          rw [sum_div]
          refine sum_le_sum fun ω _ => ?_
          by_cases hmt : meets k ω.1 ω.2
          · simp [hmt]
          · rw [if_neg hmt, mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ hZ.le
            have hnn := mul_nonneg (hcn ω.1) (hcn ω.2)
            have hle : ∑ h, c h * ind (T h = T ω.1) / mT ω.1 ≤ 1 := by
              rw [← sum_div]
              have : ∑ h, c h * ind (T h = T ω.1) = mT ω.1 := by
                simp only [mT, mass, ind]
                refine sum_congr rfl fun h _ => ?_
                split_ifs <;> ring
              rw [this]
              exact div_le_one_of_le₀ le_rfl (mass_nonneg hcn T ω.1)
            calc c ω.1 * c ω.2 * (∑ h, c h * ind (T h = T ω.1) / mT ω.1)
                ≤ c ω.1 * c ω.2 * 1 := mul_le_mul_of_nonneg_left hle hnn
              _ = _ := mul_one _
  · have : ∀ h, c h = 0 := fun h =>
      le_antisymm ((single_le_sum (fun h _ => hcn h) (mem_univ h)).trans hZ.symm.le) (hcn h)
    simp [this]

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
