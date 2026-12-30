import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.XorRigidity

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private lemma cont_finset_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Fixed-`k` strict gap: for ANY `k ≥ 1` when `b < 4 * a`, the supremum over product laws of
    length `m = k * b` is strictly less than `1 / 2`. -/
lemma xorProd_gap_fixed_k {a b : ℕ} (ha : 0 < a) (hab : a < b) (hgt : b < 4 * a)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (p₁ p₂ : Fin (k * b) → ProbDist Bool),
      have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
      Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        (1 / ((k * b : ℕ) * (subsetCard S : ℝ))) *
          shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S) ≤ 1 / 2 - γ := by
  let m := k * b
  let d := k * a
  have hm_pos : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hd_pos : 0 < d := Nat.mul_pos (by omega) ha
  have hd_lt : d < m := Nat.mul_lt_mul_of_pos_left hab (by omega)
  have h4d_gt : m < 4 * d := by dsimp [m, d]; nlinarith
  -- Define the continuous objective `obj : (Fin m → ℝ) × (Fin m → ℝ) → ℝ` on `[0, 1]^m × [0, 1]^m`
  -- matching `min_S (1 / (m * |S|)) * min_e J_S(e)` on `(x_t, y_t) = ((p₁ t).pmf true, (p₂ t).pmf true)`!
  let objS1 : (Fin m → ℝ) → ℝ := fun x => (∑ t : Fin m, binaryEntropy (x t)) / (m : ℝ)
  let objS2 : (Fin m → ℝ) → ℝ := fun y => (∑ t : Fin m, binaryEntropy (y t)) / (m : ℝ)
  let objS12_plus : (Fin m → ℝ) × (Fin m → ℝ) → Fin (d + 1) → ℝ := fun xy s =>
    ((∑ t : Fin m, xorZ (xy.1 t) (xy.2 ⟨(t.val + m - s.val) % m, Nat.mod_lt _ hm_pos⟩)) -
     (∑ j : Fin s.val, (binaryEntropy (xy.1 ⟨j.val, by omega⟩) +
       binaryEntropy (xy.2 ⟨m - s.val + j.val, by omega⟩) -
       xorZ (xy.1 ⟨j.val, by omega⟩) (xy.2 ⟨m - s.val + j.val, by omega⟩)))) / (2 * (m : ℝ))
  let objS12_minus : (Fin m → ℝ) × (Fin m → ℝ) → Fin (d + 1) → ℝ := fun xy s =>
    ((∑ t : Fin m, xorZ (xy.1 ⟨(t.val + m - s.val) % m, Nat.mod_lt _ hm_pos⟩) (xy.2 t)) -
     (∑ j : Fin s.val, (binaryEntropy (xy.1 ⟨m - s.val + j.val, by omega⟩) +
       binaryEntropy (xy.2 ⟨j.val, by omega⟩) -
       xorZ (xy.1 ⟨m - s.val + j.val, by omega⟩) (xy.2 ⟨j.val, by omega⟩)))) / (2 * (m : ℝ))
  let obj : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun xy =>
    min (min (objS1 xy.1) (objS2 xy.2))
      (min (Finset.univ.inf' Finset.univ_nonempty (objS12_plus xy))
           (Finset.univ.inf' Finset.univ_nonempty (objS12_minus xy)))
  have hcont_z : ∀ (t₁ t₂ : Fin m), Continuous (fun xy : (Fin m → ℝ) × (Fin m → ℝ) => xorZ (xy.1 t₁) (xy.2 t₂)) :=
    fun t₁ t₂ => by
      unfold xorZ
      have hc1 : Continuous (fun xy : (Fin m → ℝ) × (Fin m → ℝ) => xy.1 t₁) :=
        (continuous_apply t₁).comp continuous_fst
      have hc2 : Continuous (fun xy : (Fin m → ℝ) × (Fin m → ℝ) => xy.2 t₂) :=
        (continuous_apply t₂).comp continuous_snd
      exact continuous_binaryEntropy.comp ((hc1.add hc2).sub ((continuous_const.mul hc1).mul hc2))
  have hcont_obj : Continuous obj := by
    have hc1 : Continuous (fun xy : (Fin m → ℝ) × (Fin m → ℝ) => objS1 xy.1) :=
      (cont_finset_sum _ _ fun t _ => continuous_binaryEntropy.comp ((continuous_apply t).comp continuous_fst)).div_const _
    have hc2 : Continuous (fun xy : (Fin m → ℝ) × (Fin m → ℝ) => objS2 xy.2) :=
      (cont_finset_sum _ _ fun t _ => continuous_binaryEntropy.comp ((continuous_apply t).comp continuous_snd)).div_const _
    have hc3 : Continuous (fun xy : (Fin m → ℝ) × (Fin m → ℝ) => Finset.univ.inf' Finset.univ_nonempty (objS12_plus xy)) := by
      refine Continuous.finset_inf'_apply Finset.univ_nonempty fun s _ => ?_
      refine ((cont_finset_sum _ _ fun t _ => hcont_z t _).sub
        (cont_finset_sum _ _ fun j _ =>
          ((continuous_binaryEntropy.comp ((continuous_apply _).comp continuous_fst)).add
            (continuous_binaryEntropy.comp ((continuous_apply _).comp continuous_snd))).sub (hcont_z _ _))).div_const _
    have hc4 : Continuous (fun xy : (Fin m → ℝ) × (Fin m → ℝ) => Finset.univ.inf' Finset.univ_nonempty (objS12_minus xy)) := by
      refine Continuous.finset_inf'_apply Finset.univ_nonempty fun s _ => ?_
      refine ((cont_finset_sum _ _ fun t _ => hcont_z _ t).sub
        (cont_finset_sum _ _ fun j _ =>
          ((continuous_binaryEntropy.comp ((continuous_apply _).comp continuous_fst)).add
            (continuous_binaryEntropy.comp ((continuous_apply _).comp continuous_snd))).sub (hcont_z _ _))).div_const _
    exact (hc1.min hc2).min (hc3.min hc4)
  let K : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1) ×ˢ (Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1)
  have hK_compact : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hK_ne : K.Nonempty := ⟨(fun _ => 0, fun _ => 0), ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨xy₀, hxy₀_mem, hxy₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont_obj.continuousOn
  -- Show `obj xy₀ < 1 / 2`!
  have hmax_lt : obj xy₀ < 1 / 2 := by
    by_contra hge
    push_neg at hge
    let x := xy₀.1
    let y := xy₀.2
    have hx01 : ∀ t, 0 ≤ x t ∧ x t ≤ 1 := fun t => hxy₀_mem.1 t (Set.mem_univ t)
    have hy01 : ∀ t, 0 ≤ y t ∧ y t ≤ 1 := fun t => hxy₀_mem.2 t (Set.mem_univ t)
    let u : Fin m → ℝ := fun t => binaryEntropy (x t)
    let v : Fin m → ℝ := fun t => binaryEntropy (y t)
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hS1_ge : (m : ℝ) / 2 ≤ ∑ t : Fin m, u t := by
      have h1 : 1 / 2 ≤ objS1 x := le_trans hge (le_trans (min_le_left _ _) (min_le_left _ _))
      dsimp [objS1] at h1; rw [le_div_iff₀ hm_posR] at h1; linarith
    have hS2_ge : (m : ℝ) / 2 ≤ ∑ t : Fin m, v t := by
      have h1 : 1 / 2 ≤ objS2 y := le_trans hge (le_trans (min_le_left _ _) (min_le_right _ _))
      dsimp [objS2] at h1; rw [le_div_iff₀ hm_posR] at h1; linarith
    -- For every `s ≤ d`, `objS12_plus xy₀ s ≥ 1/2` forces `xorPsi (x j) (y (m - s + j)) = 0` for all `j < s`!
    have hpsi_plus0 : ∀ (s : ℕ) (hs : s ≤ d) (j : ℕ) (hj : j < s),
        xorPsi (x ⟨j, by omega⟩) (y ⟨m - s + j, by omega⟩) = 0 := by
      intro s hs j hj
      have h1 : 1 / 2 ≤ objS12_plus xy₀ ⟨s, Nat.lt_succ_of_le hs⟩ :=
        le_trans hge (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ _))))
      dsimp only [objS12_plus] at h1
      rw [le_div_iff₀ (by positivity)] at h1
      have hsum0 : ∑ i : Fin s, xorPsi (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩) ≤ 0 := by
        have hsplit : ∑ t : Fin m, xorZ (x t) (y ⟨(t.val + m - s) % m, Nat.mod_lt _ hm_pos⟩) ≤
            (∑ i : Fin s, xorZ (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩)) + ((m - s : ℕ) : ℝ) := by
          have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin m => t.val < s)
            (fun t => xorZ (x t) (y ⟨(t.val + m - s) % m, Nat.mod_lt _ hm_pos⟩))).symm
          rw [hpart]
          have hL : ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < s),
              xorZ (x t) (y ⟨(t.val + m - s) % m, Nat.mod_lt _ hm_pos⟩) =
              ∑ i : Fin s, xorZ (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩) := by
            let fi : Fin s → Fin m := fun i => ⟨i.val, by omega⟩
            have himg : Finset.univ.filter (fun t : Fin m => t.val < s) = Finset.univ.image fi := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro ht; exact ⟨⟨t.val, ht⟩, Fin.ext rfl⟩
              · rintro ⟨i, rfl⟩; exact i.isLt
            rw [himg, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa [fi] using congrArg Fin.val h))]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; congr 1; apply Fin.ext; dsimp only [fi]
            have : i.val + m - s = m - s + i.val := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hR : ∑ t ∈ Finset.univ.filter (fun t : Fin m => ¬ t.val < s),
              xorZ (x t) (y ⟨(t.val + m - s) % m, Nat.mod_lt _ hm_pos⟩) ≤ ((m - s : ℕ) : ℝ) := by
            have hcard : (Finset.univ.filter (fun t : Fin m => ¬ t.val < s)).card = m - s := by
              let fr : Fin (m - s) → Fin m := fun i => ⟨s + i.val, by omega⟩
              have himg : Finset.univ.filter (fun t : Fin m => ¬ t.val < s) = Finset.univ.image fr := by
                ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro ht; exact ⟨⟨t.val - s, by omega⟩, Fin.ext (by dsimp [fr]; omega)⟩
                · rintro ⟨i, rfl⟩; dsimp [fr]; omega
              rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
                have := congrArg Fin.val h; dsimp [fr] at this; omega)), Finset.card_fin]
            calc _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin m => ¬ t.val < s), (1 : ℝ) :=
                  Finset.sum_le_sum fun t _ => xorZ_le_one (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2
              _ = ((m - s : ℕ) : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
          linarith
        have hms : ((m - s : ℕ) : ℝ) + (s : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ m)
        have hpsi_eq : ∑ i : Fin s, xorPsi (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩) =
            (s : ℝ) - (∑ i : Fin s, xorZ (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩)) +
            ∑ i : Fin s, (binaryEntropy (x ⟨i.val, by omega⟩) + binaryEntropy (y ⟨m - s + i.val, by omega⟩) -
              xorZ (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩)) := by
          have : ∀ i : Fin s, xorPsi (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩) =
              1 - xorZ (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩) +
              (binaryEntropy (x ⟨i.val, by omega⟩) + binaryEntropy (y ⟨m - s + i.val, by omega⟩) -
                xorZ (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩)) := fun i => by unfold xorPsi; ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        linarith
      have hsingle := Finset.single_le_sum (f := fun i : Fin s => xorPsi (x ⟨i.val, by omega⟩) (y ⟨m - s + i.val, by omega⟩))
        (fun i _ => xorPsi_nonneg (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2) (Finset.mem_univ (⟨j, hj⟩ : Fin s))
      exact le_antisymm (le_trans hsingle hsum0) (xorPsi_nonneg (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2)
    have hpsi_minus0 : ∀ (s : ℕ) (hs : s ≤ d) (j : ℕ) (hj : j < s),
        xorPsi (y ⟨j, by omega⟩) (x ⟨m - s + j, by omega⟩) = 0 := by
      intro s hs j hj
      have h1 : 1 / 2 ≤ objS12_minus xy₀ ⟨s, Nat.lt_succ_of_le hs⟩ :=
        le_trans hge (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ _))))
      dsimp only [objS12_minus] at h1
      rw [le_div_iff₀ (by positivity)] at h1
      have hsum0 : ∑ i : Fin s, xorPsi (y ⟨i.val, by omega⟩) (x ⟨m - s + i.val, by omega⟩) ≤ 0 := by
        have hsplit : ∑ t : Fin m, xorZ (x ⟨(t.val + m - s) % m, Nat.mod_lt _ hm_pos⟩) (y t) ≤
            (∑ i : Fin s, xorZ (y ⟨i.val, by omega⟩) (x ⟨m - s + i.val, by omega⟩)) + ((m - s : ℕ) : ℝ) := by
          have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin m => t.val < s)
            (fun t => xorZ (x ⟨(t.val + m - s) % m, Nat.mod_lt _ hm_pos⟩) (y t))).symm
          rw [hpart]
          have hL : ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < s),
              xorZ (x ⟨(t.val + m - s) % m, Nat.mod_lt _ hm_pos⟩) (y t) =
              ∑ i : Fin s, xorZ (y ⟨i.val, by omega⟩) (x ⟨m - s + i.val, by omega⟩) := by
            let fi : Fin s → Fin m := fun i => ⟨i.val, by omega⟩
            have himg : Finset.univ.filter (fun t : Fin m => t.val < s) = Finset.univ.image fi := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro ht; exact ⟨⟨t.val, ht⟩, Fin.ext rfl⟩
              · rintro ⟨i, rfl⟩; exact i.isLt
            rw [himg, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa [fi] using congrArg Fin.val h))]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hidx : (⟨(i.val + m - s) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨m - s + i.val, by omega⟩ := by
              apply Fin.ext; dsimp only; have : i.val + m - s = m - s + i.val := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hidx]; unfold xorZ; congr 1; ring
          have hR : ∑ t ∈ Finset.univ.filter (fun t : Fin m => ¬ t.val < s),
              xorZ (x ⟨(t.val + m - s) % m, Nat.mod_lt _ hm_pos⟩) (y t) ≤ ((m - s : ℕ) : ℝ) := by
            have hcard : (Finset.univ.filter (fun t : Fin m => ¬ t.val < s)).card = m - s := by
              let fr : Fin (m - s) → Fin m := fun i => ⟨s + i.val, by omega⟩
              have himg : Finset.univ.filter (fun t : Fin m => ¬ t.val < s) = Finset.univ.image fr := by
                ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro ht; exact ⟨⟨t.val - s, by omega⟩, Fin.ext (by dsimp [fr]; omega)⟩
                · rintro ⟨i, rfl⟩; dsimp [fr]; omega
              rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
                have := congrArg Fin.val h; dsimp [fr] at this; omega)), Finset.card_fin]
            calc _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin m => ¬ t.val < s), (1 : ℝ) :=
                  Finset.sum_le_sum fun t _ => xorZ_le_one (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2
              _ = ((m - s : ℕ) : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
          linarith
        have hms : ((m - s : ℕ) : ℝ) + (s : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ m)
        have hpsi_eq : ∑ i : Fin s, xorPsi (y ⟨i.val, by omega⟩) (x ⟨m - s + i.val, by omega⟩) =
            (s : ℝ) - (∑ i : Fin s, xorZ (y ⟨i.val, by omega⟩) (x ⟨m - s + i.val, by omega⟩)) +
            ∑ i : Fin s, (binaryEntropy (x ⟨m - s + i.val, by omega⟩) + binaryEntropy (y ⟨i.val, by omega⟩) -
              xorZ (x ⟨m - s + i.val, by omega⟩) (y ⟨i.val, by omega⟩)) := by
          have : ∀ i : Fin s, xorPsi (y ⟨i.val, by omega⟩) (x ⟨m - s + i.val, by omega⟩) =
              1 - xorZ (y ⟨i.val, by omega⟩) (x ⟨m - s + i.val, by omega⟩) +
              (binaryEntropy (x ⟨m - s + i.val, by omega⟩) + binaryEntropy (y ⟨i.val, by omega⟩) -
                xorZ (x ⟨m - s + i.val, by omega⟩) (y ⟨i.val, by omega⟩)) := fun i => by
            unfold xorPsi xorZ; ring_nf
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        linarith
      have hsingle := Finset.single_le_sum (f := fun i : Fin s => xorPsi (y ⟨i.val, by omega⟩) (x ⟨m - s + i.val, by omega⟩))
        (fun i _ => xorPsi_nonneg (hy01 _).1 (hy01 _).2 (hx01 _).1 (hx01 _).2) (Finset.mem_univ (⟨j, hj⟩ : Fin s))
      exact le_antisymm (le_trans hsingle hsum0) (xorPsi_nonneg (hy01 _).1 (hy01 _).2 (hx01 _).1 (hx01 _).2)
    -- At `s = 0`: `u t + v t ≥ 1` for every `t : Fin m`!
    have huv_ge1 : ∀ t : Fin m, 1 ≤ u t + v t := by
      intro t
      have h1 : 1 / 2 ≤ objS12_plus xy₀ ⟨0, Nat.succ_pos d⟩ :=
        le_trans hge (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ _))))
      dsimp only [objS12_plus] at h1
      simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h1
      rw [le_div_iff₀ (by positivity)] at h1
      have hz_sum : ∑ i : Fin m, (1 - xorZ (x i) (y i)) ≤ 0 := by
        have heq : ∑ i : Fin m, xorZ (x i) (y ⟨(i.val + m) % m, Nat.mod_lt _ hm_pos⟩) =
            ∑ i : Fin m, xorZ (x i) (y i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have : (⟨(i.val + m) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i := by
            apply Fin.ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [this]
        rw [heq] at h1
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; linarith
      have ht := Finset.single_le_sum (f := fun i : Fin m => 1 - xorZ (x i) (y i))
        (fun i _ => by linarith [xorZ_le_one (hx01 i).1 (hx01 i).2 (hy01 i).1 (hy01 i).2]) (Finset.mem_univ t)
      linarith [xorZ_le_add (hx01 t).1 (hx01 t).2 (hy01 t).1 (hy01 t).2]
    -- Exact propagation: from `(s = 1, j = 0)` we get `(u_0, v_{m-1}) ∈ {(1,0), (0,1)}`,
    -- and from `(s = j + 1, j)` we get `u_j = u_0` for all `j < d`, and `v_{m-1-j} = 1 - u_0`!
    have h01_plus := (xorPsi_eq_zero_iff (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2).mp (hpsi_plus0 1 hd_pos 0 Nat.zero_lt_one)
    have h01_minus := (xorPsi_eq_zero_iff (hy01 _).1 (hy01 _).2 (hx01 _).1 (hx01 _).2).mp (hpsi_minus0 1 hd_pos 0 Nat.zero_lt_one)
    have hu_left : ∀ j : ℕ, (hj : j < d) → u ⟨j, by omega⟩ = u ⟨0, hm_pos⟩ := fun j hj => by
      have h := (xorPsi_eq_zero_iff (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2).mp (hpsi_plus0 (j + 1) (by omega) j (by omega))
      have hidx : (⟨m - (j + 1) + j, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx] at h
      have hidx1 : (⟨m - 1 + 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx1] at h01_plus
      dsimp only [u, v]
      rcases h01_plus with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    have hv_left : ∀ j : ℕ, (hj : j < d) → v ⟨j, by omega⟩ = v ⟨0, hm_pos⟩ := fun j hj => by
      have h := (xorPsi_eq_zero_iff (hy01 _).1 (hy01 _).2 (hx01 _).1 (hx01 _).2).mp (hpsi_minus0 (j + 1) (by omega) j (by omega))
      have hidx : (⟨m - (j + 1) + j, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx] at h
      have hidx1 : (⟨m - 1 + 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx1] at h01_minus
      dsimp only [u, v]
      rcases h01_minus with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    have hu_right : ∀ j : ℕ, (hj : j < d) → u ⟨m - 1 - j, by omega⟩ = u ⟨m - 1, by omega⟩ := fun j hj => by
      have h := (xorPsi_eq_zero_iff (hy01 _).1 (hy01 _).2 (hx01 _).1 (hx01 _).2).mp (hpsi_minus0 (j + 1) (by omega) 0 (by omega))
      have hidx : (⟨m - (j + 1) + 0, by omega⟩ : Fin m) = ⟨m - 1 - j, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx] at h
      have hidx1 : (⟨m - 1 + 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx1] at h01_minus
      dsimp only [u, v]
      rcases h01_minus with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    have hv_right : ∀ j : ℕ, (hj : j < d) → v ⟨m - 1 - j, by omega⟩ = v ⟨m - 1, by omega⟩ := fun j hj => by
      have h := (xorPsi_eq_zero_iff (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2).mp (hpsi_plus0 (j + 1) (by omega) 0 (by omega))
      have hidx : (⟨m - (j + 1) + 0, by omega⟩ : Fin m) = ⟨m - 1 - j, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx] at h
      have hidx1 : (⟨m - 1 + 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx1] at h01_plus
      dsimp only [u, v]
      rcases h01_plus with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    have hidx1 : (⟨m - 1 + 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx1] at h01_plus h01_minus
    have h0_ge := huv_ge1 ⟨0, hm_pos⟩
    have hm1_ge := huv_ge1 ⟨m - 1, by omega⟩
    -- Helper: if `g t = 0` on `[0, d)` and `[m - d, m)` and `g t ≤ 1`, then `∑ t, g t < m / 2`!
    have hkill : ∀ (g : Fin m → ℝ), (∀ t, g t ≤ 1) →
        (∀ j, (hj : j < d) → g ⟨j, by omega⟩ = 0) →
        (∀ j, (hj : j < d) → g ⟨m - 1 - j, by omega⟩ = 0) →
        ∑ t : Fin m, g t < (m : ℝ) / 2 := by
      intro g hg hL hR
      let S_zero := Finset.univ.filter (fun t : Fin m => t.val < d ∨ m - d ≤ t.val)
      have hpart : ∑ t : Fin m, g t = (∑ t ∈ S_zero, g t) + (∑ t ∈ Finset.univ \ S_zero, g t) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hpart]
      have hZ : ∑ t ∈ S_zero, g t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        rcases (Finset.mem_filter.mp ht).2 with h1 | h2
        · exact hL t.val h1
        · have hidx : (⟨m - 1 - (m - 1 - t.val), by omega⟩ : Fin m) = t := Fin.ext (by dsimp only; omega)
          rw [← hidx]; exact hR (m - 1 - t.val) (by omega)
      have hC_card : (Finset.univ \ S_zero).card ≤ m - min m (2 * d) := by
        by_cases h2d : 2 * d ≤ m
        · have hle : (Finset.univ \ S_zero).card = m - 2 * d := by
            let fm : Fin (m - 2 * d) → Fin m := fun i => ⟨d + i.val, by omega⟩
            have himg : Finset.univ \ S_zero = Finset.univ.image fm := by
              ext t; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, Finset.mem_image, S_zero]
              push_neg
              constructor
              · intro ⟨h1, h2⟩; exact ⟨⟨t.val - d, by omega⟩, Fin.ext (by dsimp [fm]; omega)⟩
              · rintro ⟨i, rfl⟩; dsimp [fm]; omega
            rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
              have := congrArg Fin.val h; dsimp [fm] at this; omega)), Finset.card_fin]
          rw [hle, min_eq_right h2d]
        · have hemp : Finset.univ \ S_zero = ∅ := by
            ext t; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, Finset.notMem_empty, iff_false, S_zero]
            intro h; rcases not_or.mp h with ⟨h1, h2⟩; omega
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      have hC : ∑ t ∈ Finset.univ \ S_zero, g t ≤ ((m - min m (2 * d) : ℕ) : ℝ) := by
        calc _ ≤ ∑ _t ∈ Finset.univ \ S_zero, (1 : ℝ) := Finset.sum_le_sum fun t _ => hg t
          _ = ((Finset.univ \ S_zero).card : ℝ) := by simp
          _ ≤ ((m - min m (2 * d) : ℕ) : ℝ) := by exact_mod_cast hC_card
      have hlt : 2 * (m - min m (2 * d)) < m := by omega
      have hltR : 2 * ((m - min m (2 * d) : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      linarith
    rcases h01_plus with ⟨hu0, hvm1⟩ | ⟨hu0, hvm1⟩ <;> rcases h01_minus with ⟨hv0, hum1⟩ | ⟨hv0, hum1⟩
    · -- `u_0 = 1, v_{m-1} = 0, v_0 = 1, u_{m-1} = 0` contradicts `u_{m-1} + v_{m-1} ≥ 1`!
      dsimp only [u, v] at hm1_ge; linarith
    · -- `u_0 = 1, v_{m-1} = 0, v_0 = 0, u_{m-1} = 1`: `v = 0` on both ends, contradicts `hS2_ge`!
      have := hkill v (fun t => InfoTheory.Known.binaryEntropy_le_one (hy01 t).1 (hy01 t).2)
        (fun j hj => (hv_left j hj).trans hv0) (fun j hj => (hv_right j hj).trans hvm1)
      linarith
    · -- `u_0 = 0, v_{m-1} = 1, v_0 = 1, u_{m-1} = 0`: `u = 0` on both ends, contradicts `hS1_ge`!
      have := hkill u (fun t => InfoTheory.Known.binaryEntropy_le_one (hx01 t).1 (hx01 t).2)
        (fun j hj => (hu_left j hj).trans hu0) (fun j hj => (hu_right j hj).trans hum1)
      linarith
    · -- `u_0 = 0, v_{m-1} = 1, v_0 = 0, u_{m-1} = 1` contradicts `u_0 + v_0 ≥ 1`!
      dsimp only [u, v] at h0_ge; linarith
  -- Therefore `γ = 1 / 2 - obj xy₀ > 0` works for all `p₁, p₂`!
  refine ⟨1 / 2 - obj xy₀, by linarith, fun p₁ p₂ => ?_⟩
  let xy : (Fin m → ℝ) × (Fin m → ℝ) := (fun t => (p₁ t).pmf true, fun t => (p₂ t).pmf true)
  have hxy_mem : xy ∈ K := ⟨fun t _ => ⟨(p₁ t).nonneg true, by
      have := (p₁ t).sum_one; rw [Fintype.sum_bool] at this; linarith [(p₁ t).nonneg false]⟩,
    fun t _ => ⟨(p₂ t).nonneg true, by
      have := (p₂ t).sum_one; rw [Fintype.sum_bool] at this; linarith [(p₂ t).nonneg false]⟩⟩
  have hle_obj : Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      (1 / ((m : ℕ) * (subsetCard S : ℝ))) *
        shortMinJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) S) ≤ obj xy := by
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s1)) ?_
      have hmin := Finset.inf'_le (f := fun e : Fin (d + 1) × Fin (d + 1) =>
        shortJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) .s1 e.1.val e.2.val
          (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt))
        (Finset.mem_univ ((⟨0, Nat.succ_pos d⟩, ⟨0, Nat.succ_pos d⟩)))
      have hsc : (subsetCard .s1 : ℝ) = 1 := by norm_num [subsetCard]
      rw [hsc, mul_one, one_div_mul_eq_div]
      refine le_trans (div_le_div_of_nonneg_right hmin hm_posR.le) (le_of_eq ?_)
      rw [five_interval_exact_le xorMac hd_lt p₁ p₂ .s1 0 0 (Nat.zero_le _) (Nat.zero_le _) le_rfl]
      simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      dsimp only [objS1, xy]; congr 1
      refine Finset.sum_congr rfl fun t _ => by rw [(xorMac_formulas _ _).1, shannonEntropy_bool_eq_binaryEntropy]
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s2)) ?_
      have hmin := Finset.inf'_le (f := fun e : Fin (d + 1) × Fin (d + 1) =>
        shortJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) .s2 e.1.val e.2.val
          (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt))
        (Finset.mem_univ ((⟨0, Nat.succ_pos d⟩, ⟨0, Nat.succ_pos d⟩)))
      have hsc : (subsetCard .s2 : ℝ) = 1 := by norm_num [subsetCard]
      rw [hsc, mul_one, one_div_mul_eq_div]
      refine le_trans (div_le_div_of_nonneg_right hmin hm_posR.le) (le_of_eq ?_)
      rw [five_interval_exact_le xorMac hd_lt p₁ p₂ .s2 0 0 (Nat.zero_le _) (Nat.zero_le _) le_rfl]
      simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      dsimp only [objS2, xy]; congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmod : (⟨(t.val + m) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = t := by
        apply Fin.ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
      rw [hmod, (xorMac_formulas _ _).2.1, shannonEntropy_bool_eq_binaryEntropy]
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s12)) ?_
      apply Finset.le_inf'; intro s _
      have hs : s.val ≤ d := Nat.lt_succ_iff.mp s.isLt
      have hmin := Finset.inf'_le (f := fun e : Fin (d + 1) × Fin (d + 1) =>
        shortJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) .s12 e.1.val e.2.val
          (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt))
        (Finset.mem_univ ((⟨0, Nat.succ_pos d⟩, s)))
      have hsc : (subsetCard .s12 : ℝ) = 2 := by norm_num [subsetCard]
      rw [hsc, mul_comm (m : ℝ) 2, one_div_mul_eq_div]
      refine le_trans (div_le_div_of_nonneg_right hmin (by positivity)) (le_of_eq ?_)
      rw [five_interval_exact_le xorMac hd_lt p₁ p₂ .s12 0 s.val (Nat.zero_le _) hs (Nat.zero_le _)]
      simp only [Nat.sub_zero]
      dsimp only [objS12_plus, xy]; congr 1; congr 1
      · refine Finset.sum_congr rfl fun t _ => by rw [(xorMac_formulas _ _).2.2.1]; rfl
      · refine Finset.sum_congr rfl fun j _ => by
          rw [(xorMac_formulas _ _).2.2.2, shannonEntropy_bool_eq_binaryEntropy, shannonEntropy_bool_eq_binaryEntropy]; rfl
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s12)) ?_
      apply Finset.le_inf'; intro s _
      have hs : s.val ≤ d := Nat.lt_succ_iff.mp s.isLt
      have hmin := Finset.inf'_le (f := fun e : Fin (d + 1) × Fin (d + 1) =>
        shortJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) .s12 e.1.val e.2.val
          (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt))
        (Finset.mem_univ ((s, ⟨0, Nat.succ_pos d⟩)))
      have hsc : (subsetCard .s12 : ℝ) = 2 := by norm_num [subsetCard]
      rw [hsc, mul_comm (m : ℝ) 2, one_div_mul_eq_div]
      refine le_trans (div_le_div_of_nonneg_right hmin (by positivity)) (le_of_eq ?_)
      rw [five_interval_exact_ge xorMac hd_lt p₁ p₂ .s12 s.val 0 hs (Nat.zero_le _) (Nat.zero_le _)]
      simp only [Nat.sub_zero]
      dsimp only [objS12_minus, xy]; congr 1; congr 1
      · refine Finset.sum_congr rfl fun t _ => by rw [(xorMac_formulas _ _).2.2.1]; rfl
      · refine Finset.sum_congr rfl fun j _ => by
          rw [(xorMac_formulas _ _).2.2.2, shannonEntropy_bool_eq_binaryEntropy, shannonEntropy_bool_eq_binaryEntropy]; rfl
  have hle_max : obj xy ≤ obj xy₀ := hxy₀_max hxy_mem
  linarith

/-- Theorem 4(2) converse: for `a / b > 1 / 4` (i.e., `b < 4 * a`), `xorProdRay a b ha hab < 1 / 2`. -/
theorem xorProdRay_lt_half_of_gt_quarter (a b : ℕ) (ha : 0 < a) (hab : a < b) (hgt : b < 4 * a) :
    xorProdRay a b ha hab < 1 / 2 := by
  obtain ⟨K₀, γ_big, hγ_big, hbig⟩ := xorProd_gap_large_k ha hab hgt
  -- Take the minimum of `γ_big` and the finitely many `γ_k` for `1 ≤ k < K₀`!
  have hsmall : ∀ k : Fin K₀, ∃ γ : ℝ, 0 < γ ∧ (∀ (hk : 1 ≤ k.val) (p₁ p₂ : Fin (k.val * b) → ProbDist Bool),
      have hd : k.val * a < k.val * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
      Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        (1 / ((k.val * b : ℕ) * (subsetCard S : ℝ))) *
          shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S) ≤ 1 / 2 - γ) := fun k => by
    by_cases hk : 1 ≤ k.val
    · obtain ⟨γ, hγ, h⟩ := xorProd_gap_fixed_k ha hab hgt k.val hk
      exact ⟨γ, hγ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose γ_small hγ_small_pos hγ_small using hsmall
  let γ_all : ℝ := if hne : (Finset.univ : Finset (Fin K₀)).Nonempty then
      min γ_big (Finset.univ.inf' hne γ_small) else γ_big
  have hγ_all_pos : 0 < γ_all := by
    dsimp only [γ_all]
    split_ifs with hne
    · exact lt_min hγ_big (by rw [Finset.lt_inf'_iff]; intro k _; exact hγ_small_pos k)
    · exact hγ_big
  have hsup_le : xorProdRay a b ha hab ≤ 1 / 2 - γ_all := by
    apply csSup_le
    · refine ⟨_, 1, le_rfl, fun _ => ProbDist.uniform (α := Bool), fun _ => ProbDist.uniform (α := Bool), rfl⟩
    · rintro R ⟨k, hk, p₁, p₂, rfl⟩
      by_cases hk_lt : k < K₀
      · have hne : (Finset.univ : Finset (Fin K₀)).Nonempty := ⟨⟨k, hk_lt⟩, Finset.mem_univ _⟩
        have hle1 := hγ_small ⟨k, hk_lt⟩ hk p₁ p₂
        have hle2 : γ_all ≤ γ_small ⟨k, hk_lt⟩ := by
          dsimp only [γ_all]; rw [dif_pos hne]
          exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ _))
        linarith
      · push_neg at hk_lt
        have hle1 := hbig k hk_lt hk p₁ p₂
        have hle2 : γ_all ≤ γ_big := by
          dsimp only [γ_all]; split_ifs
          · exact min_le_left _ _
          · exact le_rfl
        linarith
  linarith

/-- Theorem 4(2) (Sharp `α = 1/4` Product-Law Threshold on Binary XOR):
    `xorProdRay a b ha hab = 1 / 2 ↔ 4 * a ≤ b` (equivalently `a / b ≤ 1 / 4`). -/
theorem theorem4_xor_part2 (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    xorProdRay a b ha hab = 1 / 2 ↔ 4 * a ≤ b := by
  constructor
  · intro heq
    by_contra hgt
    push_neg at hgt
    have hlt := xorProdRay_lt_half_of_gt_quarter a b ha hab hgt
    linarith
  · exact xorProdRay_eq_half_of_le_quarter a b ha hab

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

