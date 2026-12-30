import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.FixedBlocklength

/-!
# Theorem 1: Fixed-Blocklength Jensen Violations and Sign Reversal (Main Assembly)

Completes Theorem 1 of *Fixed-Blocklength Jensen Violations, Exact Asymptotics, and Boundary
Convexity for the Insertion--Deletion Channel*:
- `layer_add_one_approx`: layer `n + 1` contribution `n * t * i * R_n(P) + O(t^2)`
- `layer_n_approx`: layer `n` contribution `(1 - n*t*(d+i))*H(P) - 2*d*i*E_P[b(X)]*t^2*log2(1/t) + O(t^2)` on `N_nbhd n`
- `far_layers_approx`: layers `|ℓ - n| ≥ 2` contribute `O(t^2)`
- `idsMI_expansion_N_nbhd`: eq. (12) uniformly on `N_nbhd n`
- `thm1_uniform_expansion`: eq. (9) for `I_{U_n}(X^n; Y)`
- `thm1_maxMI_expansion`: eq. (9) for `J_n(td, ti)` via Pinsker neighborhood reduction
- `thm1_jensen_gap`, `thm1_strict_violation`, `thm1_strict_satisfaction`: eq. (11) and strict sign assertions
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ## Layer `n + 1` approximation -/

lemma layer_add_one_approx (n : ℕ) (hn : 2 ≤ n) (d i : ℝ) (hd : 0 ≤ d) (hi : 0 ≤ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t) (hsum : t * d + t * i ≤ 1 / 2)
      (P : ProbDist (Fin n → Bool)),
      |(if hpos : 0 < (lengthDist (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
            (mul_nonneg (le_of_lt ht) hi) (by linarith) n).pmf ⟨n + 1, by omega⟩ then
          (lengthDist (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
            (mul_nonneg (le_of_lt ht) hi) (by linarith) n).pmf ⟨n + 1, by omega⟩ *
          mutualInfo (channelJointDist P (layerChannel (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
            (mul_nonneg (le_of_lt ht) hi) (by linarith) n ⟨n + 1, by omega⟩ hpos))
        else 0) -
       (n : ℝ) * t * i * R_n n (by omega) P| ≤ C * t ^ 2 := by
  by_cases hi0 : i = 0
  · refine ⟨0, le_rfl, fun t ht hsum P => ?_⟩
    subst hi0
    have hL0 : (lengthDist (t * d) (t * 0) (by positivity) (by positivity) (by linarith) n).pmf ⟨n + 1, by omega⟩ = 0 := by
      rw [lengthDist_pmf_eq_sum_edit]
      refine Finset.sum_eq_zero (fun e _ => ?_)
      split_ifs with hlen
      · rw [editDist_pmf_eq]
        have hlen' := editLenSum_eq e
        dsimp only at hlen
        have hkI : 1 ≤ kIns e := by omega
        rw [mul_zero, zero_pow (by omega : kIns e ≠ 0), mul_zero, zero_mul]
      · rfl
    rw [dif_neg (by linarith)]; simp
  · have hi_pos : 0 < i := lt_of_le_of_ne hi (Ne.symm hi0)
    have hn0 : 0 < n := by omega
    set a : ℝ := d + i
    have ha_pos : 0 < a := by linarith
    set Ctail2 : ℝ := (3 : ℝ) ^ n * a ^ 2
    set Ctail3 : ℝ := (3 : ℝ) ^ n * a ^ 3
    set Ktv : ℝ := Ctail3 / ((n : ℝ) * i * (1 / 2 : ℝ) ^ (n - 1))
    set C1 : ℝ := (n : ℝ) * i * (n : ℝ) * a + Ctail2
    set C2 : ℝ := ((n : ℝ) * i + C1 / (2 * a)) * (2 * Ktv * (n : ℝ) / (2 * a) + 24 * Real.sqrt Ktv)
    refine ⟨C1 * ((n : ℝ) + 1) + C2, by positivity, fun t ht hsum P => ?_⟩
    have hta : t * a ≤ 1 / 2 := by linarith
    have ht_le : t ≤ 1 / (2 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
    set pd := t * d
    set pi := t * i
    have hpd : 0 ≤ pd := by positivity
    have hpi : 0 ≤ pi := by positivity
    have hp : pd + pi ≤ 1 := by linarith
    set Ldist := lengthDist pd pi hpd hpi hp n
    set ℓ : Fin (2 * n + 1) := ⟨n + 1, by omega⟩
    set p_main : ℝ := (n : ℝ) * pi * (1 - pd - pi) ^ (n - 1)
    set Rtail := ∑ e : Fin n → Edit,
      if (∑ j : Fin n, editLen (e j) = n + 1) ∧ 3 ≤ kDel e + kIns e then
        (editDist pd pi hpd hpi hp n).pmf e
      else 0
    have hL_split : Ldist.pmf ℓ = p_main + Rtail := by
      rw [lengthDist_pmf_eq_sum_edit]
      have hpart : ∀ e : Fin n → Edit,
          (if ∑ j : Fin n, editLen (e j) = n + 1 then (editDist pd pi hpd hpi hp n).pmf e else 0) =
          (if kDel e = 0 ∧ kIns e = 1 then (editDist pd pi hpd hpi hp n).pmf e else 0) +
          (if (∑ j : Fin n, editLen (e j) = n + 1) ∧ 3 ≤ kDel e + kIns e then
            (editDist pd pi hpd hpi hp n).pmf e else 0) := by
        intro e
        have hlen := editLenSum_eq e
        by_cases h1 : ∑ j : Fin n, editLen (e j) = n + 1
        · by_cases hk : kDel e = 0
          · have hkI : kIns e = 1 := by omega
            have hnot3 : ¬ (3 ≤ kDel e + kIns e) := by omega
            simp [h1, hkI, hk]
          · have h3 : 3 ≤ kDel e + kIns e := by omega
            have hnot1 : ¬ (kDel e = 0 ∧ kIns e = 1) := fun ⟨hD, _⟩ => hk hD
            rw [if_pos h1, if_neg hnot1, if_pos ⟨h1, h3⟩, zero_add]
        · have hnot1 : ¬ (kDel e = 0 ∧ kIns e = 1) := fun ⟨hD, hI⟩ => h1 (by omega)
          rw [if_neg h1, if_neg hnot1, if_neg (fun h => h1 h.1), add_zero]
      rw [Finset.sum_congr rfl (fun e _ => hpart e), Finset.sum_add_distrib]
      congr 1
      have hsingle : (∑ e : Fin n → Edit, if kDel e = 0 ∧ kIns e = 1 then (editDist pd pi hpd hpi hp n).pmf e else 0) =
          ∑ j : Fin n, (editDist pd pi hpd hpi hp n).pmf (Function.update (fun _ => Edit.K) j Edit.I) := by
        rw [← Finset.sum_filter]
        have hset : Finset.univ.filter (fun e : Fin n → Edit => kDel e = 0 ∧ kIns e = 1) =
            Finset.univ.image (fun j : Fin n => Function.update (fun _ => Edit.K) j Edit.I) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, kDel_zero_kIns_one_iff]
          exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
        rw [hset, Finset.sum_image]
        intro j1 _ j2 _ h
        by_contra hne
        have h1 := congrFun h j1; dsimp only at h1
        rw [Function.update_self, Function.update_of_ne hne] at h1; cases h1
      rw [hsingle]
      have hterm : ∀ j : Fin n,
          (editDist pd pi hpd hpi hp n).pmf (Function.update (fun _ => Edit.K) j Edit.I) =
          pi * (1 - pd - pi) ^ (n - 1) := by
        intro j
        rw [editDist_pmf_eq]
        have h01 := (kDel_zero_kIns_one_iff (Function.update (fun _ => Edit.K) j Edit.I)).mpr ⟨j, rfl⟩
        rw [h01.1, h01.2]; simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [p_main]; ring
    have hRtail_nn : 0 ≤ Rtail := Finset.sum_nonneg (fun e _ => by
      split_ifs
      · exact (editDist _ _ _ _ _ _).nonneg e
      · exact le_rfl)
    have hRtail_le3 : Rtail ≤ Ctail3 * t ^ 3 := by
      calc Rtail
          ≤ ∑ e : Fin n → Edit, if 3 ≤ kDel e + kIns e then (editDist pd pi hpd hpi hp n).pmf e else 0 := by
            refine Finset.sum_le_sum (fun e _ => ?_)
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.2 h2
            · exact (editDist _ _ _ _ _ _).nonneg e
            · exact le_rfl
        _ ≤ (3 : ℝ) ^ n * (pd + pi) ^ 3 := editDist_tail_le pd pi hpd hpi hp 3
        _ = Ctail3 * t ^ 3 := by simp only [Ctail3, pd, pi, a]; ring
    have hRtail_le2 : Rtail ≤ Ctail2 * t ^ 2 := by
      calc Rtail ≤ Ctail3 * t ^ 3 := hRtail_le3
        _ = Ctail2 * (t * a) * t ^ 2 := by simp only [Ctail2, Ctail3]; ring
        _ ≤ Ctail2 * 1 * t ^ 2 := by nlinarith [show 0 ≤ Ctail2 * t ^ 2 by positivity]
        _ = Ctail2 * t ^ 2 := by ring
    have hL_lower : (n : ℝ) * pi * (1 / 2 : ℝ) ^ (n - 1) ≤ Ldist.pmf ℓ := by
      rw [hL_split]
      have hpow : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 - pd - pi) ^ (n - 1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) _
      have h1 : (n : ℝ) * pi * (1 / 2 : ℝ) ^ (n - 1) ≤ p_main :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith
    have hpos : 0 < Ldist.pmf ℓ := lt_of_lt_of_le (by positivity) hL_lower
    rw [dif_pos hpos]
    have hL_approx : |Ldist.pmf ℓ - (n : ℝ) * t * i| ≤ C1 * t ^ 2 := by
      rw [hL_split]
      have h1 : |p_main - (n : ℝ) * t * i| ≤ (n : ℝ) * i * (n : ℝ) * a * t ^ 2 := by
        have hsub : p_main - (n : ℝ) * t * i = (n : ℝ) * t * i * ((1 - (pd + pi)) ^ (n - 1) - 1) := by
          simp only [p_main, pi]; ring
        rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
        have hp1 := one_sub_pow_sub_one_abs (n - 1) (a := pd + pi) (by linarith) hp
        have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hpdpi : pd + pi = t * a := by simp only [pd, pi, a]; ring
        calc (n : ℝ) * t * i * |(1 - (pd + pi)) ^ (n - 1) - 1|
            ≤ (n : ℝ) * t * i * (((n - 1 : ℕ) : ℝ) * (pd + pi)) := mul_le_mul_of_nonneg_left hp1 (by positivity)
          _ ≤ (n : ℝ) * t * i * ((n : ℝ) * (t * a)) := by
              rw [hpdpi]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1 (by positivity)) (by positivity)
          _ = (n : ℝ) * i * (n : ℝ) * a * t ^ 2 := by ring
      calc |p_main + Rtail - (n : ℝ) * t * i|
          = |(p_main - (n : ℝ) * t * i) + Rtail| := by ring_nf
        _ ≤ |p_main - (n : ℝ) * t * i| + |Rtail| := abs_add_le _ _
        _ = |p_main - (n : ℝ) * t * i| + Rtail := by rw [abs_of_nonneg hRtail_nn]
        _ ≤ C1 * t ^ 2 := by simp only [C1]; nlinarith
    have htv_x : ∀ x : Fin n → Bool,
        tvDistance (layerChannel pd pi hpd hpi hp n ℓ hpos x) (insChannel n hn0 x) ≤ Ktv * t ^ 2 := by
      intro x
      have hdecomp : ∀ y : Fin (n + 1) → Bool,
          idsProb pd pi (List.ofFn x) (List.ofFn y) =
            p_main * (insChannel n hn0 x).pmf y +
            ∑ e : Fin n → Edit,
              if (∑ j : Fin n, editLen (e j) = n + 1) ∧ 3 ≤ kDel e + kIns e then
                (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
              else 0 := by
        intro y
        rw [idsProb_eq_sum_editOutProb pd pi hpd hpi hp]
        have hpart : ∀ e : Fin n → Edit,
            (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) =
            (if kDel e = 0 ∧ kIns e = 1 then (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) else 0) +
            (if (∑ j : Fin n, editLen (e j) = n + 1) ∧ 3 ≤ kDel e + kIns e then
              (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) else 0) := by
          intro e
          have hlen := editLenSum_eq e
          by_cases h1 : ∑ j : Fin n, editLen (e j) = n + 1
          · by_cases hk : kDel e = 0
            · have hkI : kIns e = 1 := by omega
              have hnot3 : ¬ (3 ≤ kDel e + kIns e) := by omega
              simp [h1, hkI, hk]
            · have h3 : 3 ≤ kDel e + kIns e := by omega
              have hnot1 : ¬ (kDel e = 0 ∧ kIns e = 1) := fun ⟨hD, _⟩ => hk hD
              rw [if_neg hnot1, if_pos ⟨h1, h3⟩, zero_add]
          · have hnot1 : ¬ (kDel e = 0 ∧ kIns e = 1) := fun ⟨hD, hI⟩ => h1 (by omega)
            have h0 : editOutProb x e (List.ofFn y) = 0 :=
              editOutProb_eq_zero_of_len_ne x e (List.ofFn y) (by rw [List.length_ofFn]; exact h1)
            rw [h0, mul_zero, if_neg hnot1, if_neg (fun h => h1 h.1), add_zero]
        rw [Finset.sum_congr rfl (fun e _ => hpart e), Finset.sum_add_distrib]
        congr 1
        have hsingle : (∑ e : Fin n → Edit, if kDel e = 0 ∧ kIns e = 1 then
              (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) else 0) =
            ∑ j : Fin n, (editDist pd pi hpd hpi hp n).pmf (Function.update (fun _ => Edit.K) j Edit.I) *
              editOutProb x (Function.update (fun _ => Edit.K) j Edit.I) (List.ofFn y) := by
          rw [← Finset.sum_filter]
          have hset : Finset.univ.filter (fun e : Fin n → Edit => kDel e = 0 ∧ kIns e = 1) =
              Finset.univ.image (fun j : Fin n => Function.update (fun _ => Edit.K) j Edit.I) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, kDel_zero_kIns_one_iff]
            exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
          rw [hset, Finset.sum_image]
          intro j1 _ j2 _ h
          by_contra hne
          have h1 := congrFun h j1; dsimp only at h1
          rw [Function.update_self, Function.update_of_ne hne] at h1; cases h1
        rw [hsingle]
        simp_rw [editOutProb_singleIns]
        have hterm : ∀ j : Fin n,
            (editDist pd pi hpd hpi hp n).pmf (Function.update (fun _ => Edit.K) j Edit.I) =
            pi * (1 - pd - pi) ^ (n - 1) := by
          intro j
          rw [editDist_pmf_eq]
          have h01 := (kDel_zero_kIns_one_iff (Function.update (fun _ => Edit.K) j Edit.I)).mpr ⟨j, rfl⟩
          rw [h01.1, h01.2]; simp
        simp_rw [hterm, ← mul_assoc, ← Finset.mul_sum]
        simp only [insChannel, p_main]
        have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp
      change (1 / 2 : ℝ) * ∑ y : Fin (n + 1) → Bool,
        |(layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y - (insChannel n hn0 x).pmf y| ≤ Ktv * t ^ 2
      have hterm_le : ∀ y : Fin (n + 1) → Bool,
          |(layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y - (insChannel n hn0 x).pmf y| ≤
          (Rtail / Ldist.pmf ℓ) * (insChannel n hn0 x).pmf y +
          (∑ e : Fin n → Edit,
            if (∑ j : Fin n, editLen (e j) = n + 1) ∧ 3 ≤ kDel e + kIns e then
              (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
            else 0) / Ldist.pmf ℓ := by
        intro y
        simp only [layerChannel]
        rw [hdecomp y, add_div]
        set Rxy := ∑ e : Fin n → Edit,
          if (∑ j : Fin n, editLen (e j) = n + 1) ∧ 3 ≤ kDel e + kIns e then
            (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
          else 0
        have hRxy_nn : 0 ≤ Rxy := Finset.sum_nonneg (fun e _ => by
          split_ifs
          · exact mul_nonneg ((editDist _ _ _ _ _ _).nonneg e) (editOutProb_nonneg x e _)
          · exact le_rfl)
        have hdiff : p_main * (insChannel n hn0 x).pmf y / Ldist.pmf ℓ + Rxy / Ldist.pmf ℓ -
              (insChannel n hn0 x).pmf y =
            -(Rtail / Ldist.pmf ℓ) * (insChannel n hn0 x).pmf y + Rxy / Ldist.pmf ℓ := by
          have hLne : Ldist.pmf ℓ ≠ 0 := ne_of_gt hpos
          rw [hL_split] at hLne ⊢; field_simp; ring
        rw [hdiff]
        calc |-(Rtail / Ldist.pmf ℓ) * (insChannel n hn0 x).pmf y + Rxy / Ldist.pmf ℓ|
            ≤ |-(Rtail / Ldist.pmf ℓ) * (insChannel n hn0 x).pmf y| + |Rxy / Ldist.pmf ℓ| := abs_add_le _ _
          _ = (Rtail / Ldist.pmf ℓ) * (insChannel n hn0 x).pmf y + Rxy / Ldist.pmf ℓ := by
              rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hRtail_nn (le_of_lt hpos)),
                  abs_of_nonneg ((insChannel n hn0 x).nonneg y),
                  abs_of_nonneg (div_nonneg hRxy_nn (le_of_lt hpos))]
      have hsum_Rxy : (∑ y : Fin (n + 1) → Bool, ∑ e : Fin n → Edit,
            if (∑ j : Fin n, editLen (e j) = n + 1) ∧ 3 ≤ kDel e + kIns e then
              (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
            else 0) = Rtail := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        split_ifs with h
        · rw [← Finset.mul_sum, sum_editOutProb_eq_one x e ℓ h.1, mul_one]
        · simp
      calc (1 / 2 : ℝ) * ∑ y : Fin (n + 1) → Bool,
            |(layerChannel pd pi hpd hpi hp n ℓ hpos x).pmf y - (insChannel n hn0 x).pmf y|
          ≤ (1 / 2 : ℝ) * ∑ y : Fin (n + 1) → Bool,
              ((Rtail / Ldist.pmf ℓ) * (insChannel n hn0 x).pmf y +
              (∑ e : Fin n → Edit,
                if (∑ j : Fin n, editLen (e j) = n + 1) ∧ 3 ≤ kDel e + kIns e then
                  (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
                else 0) / Ldist.pmf ℓ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => hterm_le y)) (by norm_num)
        _ = Rtail / Ldist.pmf ℓ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, (insChannel n hn0 x).sum_one,
                mul_one, ← Finset.sum_div, hsum_Rxy]; ring
        _ ≤ (Ctail3 * t ^ 3) / ((n : ℝ) * pi * (1 / 2 : ℝ) ^ (n - 1)) :=
            div_le_div₀ (by positivity) hRtail_le3 (by positivity) hL_lower
        _ = Ktv * t ^ 2 := by
            simp only [Ktv, pi]
            have htne : t ≠ 0 := ne_of_gt ht
            have hden : (n : ℝ) * i * (1 / 2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
            field_simp
    have htv_joint : tvDistance (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
        (channelJointDist P (insChannel n hn0)) ≤ Ktv * t ^ 2 :=
      tvDistance_channelJoint_le P _ _ htv_x
    have hmi_diff : |mutualInfo (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)) -
        R_n n hn0 P| ≤ (2 * Ktv * (n : ℝ) / (2 * a) + 24 * Real.sqrt Ktv) * t := by
      unfold R_n
      have hcont := mutualInfo_continuity
        (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
        (channelJointDist P (insChannel n hn0))
      set T := tvDistance (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
        (channelJointDist P (insChannel n hn0))
      have hT_nn : 0 ≤ T := by
        unfold T tvDistance; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      have hT_le1 : T ≤ 1 := by
        unfold T tvDistance
        have hle : ∑ p, |(channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).pmf p -
            (channelJointDist P (insChannel n hn0)).pmf p| ≤ 2 := by
          calc ∑ p, |(channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).pmf p -
                (channelJointDist P (insChannel n hn0)).pmf p|
              ≤ ∑ p, ((channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)).pmf p +
                (channelJointDist P (insChannel n hn0)).pmf p) :=
                Finset.sum_le_sum (fun p _ => by
                  calc |(channelJointDist P _).pmf p - (channelJointDist P _).pmf p|
                      ≤ |(channelJointDist P _).pmf p| + |(channelJointDist P _).pmf p| := abs_sub _ _
                    _ = _ := by rw [abs_of_nonneg ((channelJointDist P _).nonneg p),
                                    abs_of_nonneg ((channelJointDist P _).nonneg p)])
            _ = 2 := by rw [Finset.sum_add_distrib, (channelJointDist P _).sum_one, (channelJointDist P _).sum_one]; norm_num
        linarith
      have hcard : Real.logb 2 (Fintype.card (Fin n → Bool) : ℝ) = (n : ℝ) := by
        simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [hcard] at hcont
      have hbin := binaryEntropy_le_six_sqrt (p := T / (1 + T)) (by positivity)
        (by rw [div_le_one (by linarith)]; linarith)
      have hsq : Real.sqrt (T / (1 + T)) ≤ Real.sqrt Ktv * t := by
        have h1 : T / (1 + T) ≤ Ktv * t ^ 2 := le_trans (div_le_self hT_nn (by linarith)) htv_joint
        calc Real.sqrt (T / (1 + T)) ≤ Real.sqrt (Ktv * t ^ 2) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt Ktv * Real.sqrt (t ^ 2) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt Ktv * t := by rw [Real.sqrt_sq (le_of_lt ht)]
      have hterm1 : 2 * T * (n : ℝ) ≤ (2 * Ktv * (n : ℝ) / (2 * a)) * t := by
        calc 2 * T * (n : ℝ) ≤ 2 * (Ktv * t ^ 2) * (n : ℝ) := by nlinarith
          _ = (2 * Ktv * (n : ℝ)) * t * t := by ring
          _ ≤ (2 * Ktv * (n : ℝ)) * (1 / (2 * a)) * t := by
              have hnn : 0 ≤ 2 * Ktv * (n : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le hnn) (le_of_lt ht)
          _ = (2 * Ktv * (n : ℝ) / (2 * a)) * t := by ring
      have hterm2 : 2 * (1 + T) * binaryEntropy (T / (1 + T)) ≤ 24 * Real.sqrt Ktv * t := by
        calc 2 * (1 + T) * binaryEntropy (T / (1 + T))
            ≤ 2 * 2 * (6 * Real.sqrt (T / (1 + T))) := by
              have hnn : 0 ≤ binaryEntropy (T / (1 + T)) := by
                unfold binaryEntropy
                have h1 := negPLogP_nonneg (p := T / (1 + T)) (by rw [div_le_one (by linarith)]; linarith)
                have h2 := negPLogP_nonneg (p := 1 - T / (1 + T)) (by linarith [show 0 ≤ T / (1 + T) by positivity])
                linarith
              nlinarith
          _ ≤ 24 * (Real.sqrt Ktv * t) := by linarith
          _ = 24 * Real.sqrt Ktv * t := by ring
      linarith
    have hRn_le : |R_n n hn0 P| ≤ (n : ℝ) + 1 := by
      unfold R_n
      have hnn := mutualInfo_nonneg (channelJointDist P (insChannel n hn0))
      have hle : mutualInfo (channelJointDist P (insChannel n hn0)) ≤ (n : ℝ) + 1 := by
        rw [mutualInfo_channelJoint]
        have hcond_nn : 0 ≤ ∑ x : Fin n → Bool, P.pmf x * shannonEntropy (insChannel n hn0 x) :=
          Finset.sum_nonneg (fun x _ => mul_nonneg (P.nonneg x) (shannonEntropy_nonneg _))
        have hcard := shannonEntropy_le_log2_card (channelJointDist P (insChannel n hn0)).snd
        rw [log2_eq_logb] at hcard
        simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcard
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hcard
        push_cast at hcard; linarith
      rw [abs_of_nonneg hnn]; exact hle
    have hL_le : Ldist.pmf ℓ ≤ ((n : ℝ) * i + C1 / (2 * a)) * t := by
      have h1 : Ldist.pmf ℓ ≤ (n : ℝ) * t * i + C1 * t ^ 2 := by
        have := (abs_le.mp hL_approx).2; linarith
      calc Ldist.pmf ℓ ≤ (n : ℝ) * t * i + C1 * t * t := by linarith
        _ ≤ (n : ℝ) * t * i + C1 * (1 / (2 * a)) * t := by
            have hnn : 0 ≤ C1 := by positivity
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le hnn) (le_of_lt ht)
            linarith
        _ = ((n : ℝ) * i + C1 / (2 * a)) * t := by ring
    set MI_layer := mutualInfo (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
    set MI_ins := R_n n hn0 P
    calc |Ldist.pmf ℓ * MI_layer - (n : ℝ) * t * i * MI_ins|
        = |(Ldist.pmf ℓ - (n : ℝ) * t * i) * MI_ins + Ldist.pmf ℓ * (MI_layer - MI_ins)| := by ring_nf
      _ ≤ |(Ldist.pmf ℓ - (n : ℝ) * t * i) * MI_ins| + |Ldist.pmf ℓ * (MI_layer - MI_ins)| := abs_add_le _ _
      _ = |Ldist.pmf ℓ - (n : ℝ) * t * i| * |MI_ins| + Ldist.pmf ℓ * |MI_layer - MI_ins| := by
          rw [abs_mul, abs_mul, abs_of_pos hpos]
      _ ≤ (C1 * t ^ 2) * ((n : ℝ) + 1) +
          (((n : ℝ) * i + C1 / (2 * a)) * t) * ((2 * Ktv * (n : ℝ) / (2 * a) + 24 * Real.sqrt Ktv) * t) := by
          have hmul1 : |Ldist.pmf ℓ - (n : ℝ) * t * i| * |MI_ins| ≤ (C1 * t ^ 2) * ((n : ℝ) + 1) :=
            mul_le_mul hL_approx hRn_le (abs_nonneg _) (by positivity)
          have hmul2 : Ldist.pmf ℓ * |MI_layer - MI_ins| ≤
              (((n : ℝ) * i + C1 / (2 * a)) * t) * ((2 * Ktv * (n : ℝ) / (2 * a) + 24 * Real.sqrt Ktv) * t) :=
            mul_le_mul hL_le hmi_diff (abs_nonneg _) (by positivity)
          linarith
      _ = (C1 * ((n : ℝ) + 1) + C2) * t ^ 2 := by simp only [C2]; ring

/-! ## Far layers `|ℓ - n| ≥ 2` contribution is `O(t^2)` -/

lemma far_layers_approx (n : ℕ) (hn : 2 ≤ n) (d i : ℝ) (hd : 0 ≤ d) (hi : 0 ≤ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t) (hsum : t * d + t * i ≤ 1 / 2)
      (P : ProbDist (Fin n → Bool)),
      |∑ ℓ : Fin (2 * n + 1),
        if ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1 then
          if hpos : 0 < (lengthDist (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
              (mul_nonneg (le_of_lt ht) hi) (by linarith) n).pmf ℓ then
            (lengthDist (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
              (mul_nonneg (le_of_lt ht) hi) (by linarith) n).pmf ℓ *
            mutualInfo (channelJointDist P (layerChannel (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
              (mul_nonneg (le_of_lt ht) hi) (by linarith) n ℓ hpos))
          else 0
        else 0| ≤ C * t ^ 2 := by
  set a : ℝ := d + i
  refine ⟨(n : ℝ) * (3 : ℝ) ^ n * a ^ 2, by positivity, fun t ht hsum P => ?_⟩
  set pd := t * d
  set pi := t * i
  have hpd : 0 ≤ pd := by positivity
  have hpi : 0 ≤ pi := by positivity
  have hp : pd + pi ≤ 1 := by linarith
  set Ldist := lengthDist pd pi hpd hpi hp n
  have hnn_term : ∀ ℓ : Fin (2 * n + 1),
      0 ≤ (if ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1 then
            if hpos : 0 < Ldist.pmf ℓ then
              Ldist.pmf ℓ * mutualInfo (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
            else 0
          else 0) := by
    intro ℓ
    split_ifs with h1 hpos
    · exact mul_nonneg (le_of_lt hpos) (mutualInfo_nonneg _)
    · exact le_rfl
    · exact le_rfl
  rw [abs_of_nonneg (Finset.sum_nonneg (fun ℓ _ => hnn_term ℓ))]
  -- Each layer MI is ≤ H(X) ≤ n!
  have hMI_le : ∀ (ℓ : Fin (2 * n + 1)) (hpos : 0 < Ldist.pmf ℓ),
      mutualInfo (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)) ≤ (n : ℝ) := by
    intro ℓ hpos
    have h1 : mutualInfo (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos)) ≤ shannonEntropy P := by
      have hcond := condEntropy_nonneg (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
      unfold mutualInfo
      unfold condEntropy at hcond
      rw [channelJointDist_fst]
      linarith
    have hcard := shannonEntropy_le_log2_card P
    rw [log2_eq_logb] at hcard
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcard
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hcard
    linarith
  calc ∑ ℓ : Fin (2 * n + 1),
        (if ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1 then
          if hpos : 0 < Ldist.pmf ℓ then
            Ldist.pmf ℓ * mutualInfo (channelJointDist P (layerChannel pd pi hpd hpi hp n ℓ hpos))
          else 0
        else 0)
      ≤ ∑ ℓ : Fin (2 * n + 1),
          (if ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1 then Ldist.pmf ℓ * (n : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun ℓ _ => ?_)
        split_ifs with h1 hpos
        · exact mul_le_mul_of_nonneg_left (hMI_le ℓ hpos) (le_of_lt hpos)
        · exact mul_nonneg (Ldist.nonneg ℓ) (Nat.cast_nonneg n)
        · exact le_rfl
    _ = (n : ℝ) * ∑ ℓ : Fin (2 * n + 1),
          if ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1 then Ldist.pmf ℓ else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ℓ _ => by split_ifs <;> ring)
    _ ≤ (n : ℝ) * ∑ e : Fin n → Edit,
          if 2 ≤ kDel e + kIns e then (editDist pd pi hpd hpi hp n).pmf e else 0 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
        dsimp only [Ldist]
        simp_rw [lengthDist_pmf_eq_sum_edit]
        have hpull : ∀ ℓ : Fin (2 * n + 1),
            (if ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1 then
              ∑ e : Fin n → Edit, if ∑ j : Fin n, editLen (e j) = ℓ.val then (editDist pd pi hpd hpi hp n).pmf e else 0
            else 0) =
            ∑ e : Fin n → Edit,
              if (ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1) ∧ ∑ j : Fin n, editLen (e j) = ℓ.val then
                (editDist pd pi hpd hpi hp n).pmf e else 0 := by
          intro ℓ; split_ifs with h
          · refine Finset.sum_congr rfl (fun e _ => by simp [h])
          · symm; refine Finset.sum_eq_zero (fun e _ => by simp [h])
        simp_rw [hpull]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun e _ => ?_)
        have hlen_lt : ∑ j : Fin n, editLen (e j) < 2 * n + 1 := by
          have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
            (fun j _ => show editLen (e j) ≤ 2 by cases e j <;> decide)
          simp at this; omega
        rw [Finset.sum_eq_single ⟨∑ j : Fin n, editLen (e j), hlen_lt⟩]
        · have hlen_eq := editLenSum_eq e
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; dsimp only at h1; omega
          · exact (editDist pd pi hpd hpi hp n).nonneg e
          · exact le_rfl
        · intro ℓ _ hℓ
          have hne : ∑ j : Fin n, editLen (e j) ≠ ℓ.val := fun h => hℓ (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ ≤ (n : ℝ) * ((3 : ℝ) ^ n * (pd + pi) ^ 2) :=
        mul_le_mul_of_nonneg_left (editDist_tail_le pd pi hpd hpi hp 2) (Nat.cast_nonneg n)
    _ = (n : ℝ) * (3 : ℝ) ^ n * a ^ 2 * t ^ 2 := by simp only [pd, pi, a]; ring

/-! ## Layer `n` approximation on `N_nbhd n` -/

set_option maxHeartbeats 1600000 in
lemma layer_n_approx (n : ℕ) (hn : 2 ≤ n) (d i : ℝ) (hd : 0 ≤ d) (hi : 0 ≤ i) :
    ∃ (C : ℝ) (t0 : ℝ), 0 ≤ C ∧ 0 < t0 ∧ t0 * (d + i) ≤ 1 / 2 ∧
      ∀ (t : ℝ) (ht : 0 < t) (ht0 : t ≤ t0) (hsum : t * d + t * i ≤ 1 / 2)
        (P : ProbDist (Fin n → Bool)), N_nbhd n P →
      |(if hpos : 0 < (lengthDist (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
            (mul_nonneg (le_of_lt ht) hi) (by linarith) n).pmf ⟨n, by omega⟩ then
          (lengthDist (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
            (mul_nonneg (le_of_lt ht) hi) (by linarith) n).pmf ⟨n, by omega⟩ *
          mutualInfo (channelJointDist P (layerChannel (t * d) (t * i) (mul_nonneg (le_of_lt ht) hd)
            (mul_nonneg (le_of_lt ht) hi) (by linarith) n ⟨n, by omega⟩ hpos))
        else 0) -
       ((1 - (n : ℝ) * t * (d + i)) * shannonEntropy P -
        2 * d * i * (∑ x : Fin n → Bool, P.pmf x * b_func n x) * t ^ 2 * Real.logb 2 (1 / t))| ≤
      C * t ^ 2 := by
  set a : ℝ := d + i
  have ha_nn : 0 ≤ a := by linarith
  -- Choose `t0 > 0` small enough that:
  -- 1. `t0 ≤ 1`
  -- 2. `t0 * a ≤ 1 / (4 * n)` (so `L_n ≥ p0 ≥ 3/4 ≥ 1/2` and `1 - pd - pi ≥ 1/2`)
  -- 3. `4 * (n^2 * a^2 + 3^n * a^4) * t0^2 ≤ 2^{-(n+2)}` (so `P_Y^{(n)}(y) ≥ 2^{-(n+2)}` on `N_nbhd n`)
  -- 4. For any `x ≠ y` with `A_coeff n x y > 0` and `d * i > 0`, `q = W_t^{(n)}(y|x)` satisfies
  --    `q ∈ [(1/2) d i A t^2, 2 d i A t^2]` (since `A ≥ 1/4`, `1 - n*a*t ≥ 3/4`, `L_n ∈ [1/2, 1]`,
  --    and `R4 / L_n ≤ 2 * 3^n * a^4 * t^4 ≤ (1/8) * d * i * t^2`).
  set Ctail4 : ℝ := (3 : ℝ) ^ n * a ^ 4
  set K_off : ℝ := (n : ℝ) ^ 2 * a ^ 2 + Ctail4
  -- Pick `t0` explicitly!
  set t_bound1 : ℝ := min 1 (1 / (4 * (n : ℝ) * (a + 1)))
  set t_bound2 : ℝ := Real.sqrt ((1 / 2 : ℝ) ^ (n + 2) / (4 * (K_off + 1)))
  set t_bound3 : ℝ := if hdi : 0 < d * i then Real.sqrt ((d * i) / (32 * (Ctail4 + 1))) else 1
  set t0 : ℝ := min (min t_bound1 t_bound2) t_bound3
  have ht0_pos : 0 < t0 := by
    have h1 : 0 < t_bound1 := lt_min one_pos (by positivity)
    have h2 : 0 < t_bound2 := Real.sqrt_pos.mpr (by positivity)
    have h3 : 0 < t_bound3 := by
      unfold t_bound3; split_ifs with hdi
      · exact Real.sqrt_pos.mpr (by positivity)
      · exact one_pos
    exact lt_min (lt_min h1 h2) h3
  have ht0_le1 : t0 ≤ 1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht0_a : t0 * a ≤ 1 / (4 * (n : ℝ)) := by
    have h1 : t0 ≤ 1 / (4 * (n : ℝ) * (a + 1)) :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    calc t0 * a ≤ (1 / (4 * (n : ℝ) * (a + 1))) * a := mul_le_mul_of_nonneg_right h1 ha_nn
      _ ≤ (1 / (4 * (n : ℝ) * (a + 1))) * (a + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / (4 * (n : ℝ)) := by
          have ha1 : a + 1 ≠ 0 := by linarith
          have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp
  have ht0_half : t0 * a ≤ 1 / 2 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 1 / (4 * (n : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  -- Construct uniform constant `C`:
  set CL : ℝ := (n : ℝ) ^ 2 * a ^ 2 + (n : ℝ) ^ 2 * a ^ 2 + Ctail4
  set c_low : ℝ := (1 / 2 : ℝ) ^ (n + 2)
  set L_ent : ℝ := |Real.logb 2 c_low| + 1 / Real.log 2
  set C_snd : ℝ := L_ent * (4 * K_off)
  -- Per-`(x, y)` conditional entropy error constant
  set C_cond_off : ℝ := 4 * Real.sqrt (2 * Ctail4) +
      8 * (d * i * (n : ℝ) ^ 2 * (4 * (n : ℝ) * a + 2 * CL) + 2 * Ctail4) +
      3 * d * i * (n : ℝ) ^ 2 * (2 + |Real.logb 2 (d * i / 4)| + |Real.logb 2 (d * i * (n : ℝ) ^ 2)|)
  set C_cond_diag : ℝ := 4 * K_off
  set C_cond : ℝ := (2 : ℝ) ^ n * C_cond_off + C_cond_diag
  set C_prod : ℝ := CL * (n : ℝ) + C_snd + C_cond +
      ((n : ℝ) * a + CL) * (8 * d * i * (n : ℝ) ^ 2)
  refine ⟨C_prod, t0, by positivity, ht0_pos, ht0_half, fun t ht ht0 _hsum P hP => ?_⟩
  have ht1 : t ≤ 1 := le_trans ht0 ht0_le1
  have hta : t * a ≤ 1 / (4 * (n : ℝ)) := le_trans (mul_le_mul_of_nonneg_right ht0 ha_nn) ht0_a
  have hta_half : t * a ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right ht0 ha_nn) ht0_half
  set pd := t * d
  set pi := t * i
  have hpd : 0 ≤ pd := by positivity
  have hpi : 0 ≤ pi := by positivity
  have hp : pd + pi ≤ 1 := by linarith
  set Ldist := lengthDist pd pi hpd hpi hp n
  set ℓ : Fin (2 * n + 1) := ⟨n, by omega⟩
  set p0 : ℝ := (1 - pd - pi) ^ n
  set p11 : ℝ := pd * pi * (1 - pd - pi) ^ (n - 2)
  set R4 : ℝ := ∑ e : Fin n → Edit,
    if (∑ j : Fin n, editLen (e j) = n) ∧ 4 ≤ kDel e + kIns e then
      (editDist pd pi hpd hpi hp n).pmf e
    else 0
  have hL_split : Ldist.pmf ℓ = p0 + (n : ℝ) * ((n : ℝ) - 1) * p11 + R4 := by
    rw [lengthDist_pmf_eq_sum_edit]
    have hpart : ∀ e : Fin n → Edit,
        (if ∑ j : Fin n, editLen (e j) = n then (editDist pd pi hpd hpi hp n).pmf e else 0) =
        (if kDel e = 0 ∧ kIns e = 0 then (editDist pd pi hpd hpi hp n).pmf e else 0) +
        (if kDel e = 1 ∧ kIns e = 1 then (editDist pd pi hpd hpi hp n).pmf e else 0) +
        (if (∑ j : Fin n, editLen (e j) = n) ∧ 4 ≤ kDel e + kIns e then
          (editDist pd pi hpd hpi hp n).pmf e else 0) := by
      intro e
      have hlen := editLenSum_eq e
      by_cases h1 : ∑ j : Fin n, editLen (e j) = n
      · have hDI : kDel e = kIns e := by omega
        by_cases hk0 : kDel e = 0
        · have hkI0 : kIns e = 0 := by omega
          have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 1) := by omega
          have hnot4 : ¬ (4 ≤ kDel e + kIns e) := by omega
          rw [if_pos h1, if_pos ⟨hk0, hkI0⟩, if_neg hnot1, if_neg (fun h => hnot4 h.2)]; ring
        · by_cases hk1 : kDel e = 1
          · have hkI1 : kIns e = 1 := by omega
            have hnot0 : ¬ (kDel e = 0 ∧ kIns e = 0) := by omega
            have hnot4 : ¬ (4 ≤ kDel e + kIns e) := by omega
            rw [if_pos h1, if_neg hnot0, if_pos ⟨hk1, hkI1⟩, if_neg (fun h => hnot4 h.2)]; ring
          · have h4 : 4 ≤ kDel e + kIns e := by omega
            have hnot0 : ¬ (kDel e = 0 ∧ kIns e = 0) := by omega
            have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 1) := by omega
            rw [if_pos h1, if_neg hnot0, if_neg hnot1, if_pos ⟨h1, h4⟩]; ring
      · have hnot0 : ¬ (kDel e = 0 ∧ kIns e = 0) := fun ⟨hD, hI⟩ => h1 (by omega)
        have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 1) := fun ⟨hD, hI⟩ => h1 (by omega)
        rw [if_neg h1, if_neg hnot0, if_neg hnot1, if_neg (fun h => h1 h.1)]; ring
    rw [Finset.sum_congr rfl (fun e _ => hpart e), Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1; congr 1
    · rw [Finset.sum_eq_single (fun _ : Fin n => Edit.K)]
      · have h00 := (kDel_zero_kIns_zero_iff (fun _ : Fin n => Edit.K)).mpr rfl
        rw [if_pos h00, editDist_pmf_eq, h00.1, h00.2]; simp [p0]
      · intro e _ he
        rw [if_neg (fun h => he ((kDel_zero_kIns_zero_iff e).mp h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Sum over `kDel = 1 ∧ kIns = 1`: `n*(n-1)` terms each equal to `p11`
      rw [← Finset.sum_filter]
      have hconst : ∀ e ∈ Finset.univ.filter (fun e : Fin n → Edit => kDel e = 1 ∧ kIns e = 1),
          (editDist pd pi hpd hpi hp n).pmf e = p11 := by
        intro e he
        have h11 := (Finset.mem_filter.mp he).2
        rw [editDist_pmf_eq, h11.1, h11.2, Nat.sub_sub]; simp [p11]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun e : Fin n → Edit => kDel e = 1 ∧ kIns e = 1)).card = n * (n - 1) := by
        have himg : Finset.univ.filter (fun e : Fin n → Edit => kDel e = 1 ∧ kIns e = 1) =
            (Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2)).image
              (fun q => Function.update (Function.update (fun _ : Fin n => Edit.K) q.1 Edit.D) q.2 Edit.I) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, kDel_one_kIns_one_iff]
          constructor
          · rintro ⟨a, b, hab, rfl⟩; exact ⟨(a, b), hab, rfl⟩
          · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact ⟨a, b, hab, rfl⟩
        rw [himg, Finset.card_image_of_injOn]
        · have hdiag : (Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2)).card =
              n * n - n := by
            have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
              (p := fun q : Fin n × Fin n => q.1 ≠ q.2)
            simp only [not_not, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcomp
            have heq_card : (Finset.univ.filter (fun q : Fin n × Fin n => q.1 = q.2)).card = n := by
              have h2 : Finset.univ.filter (fun q : Fin n × Fin n => q.1 = q.2) =
                  Finset.univ.image (fun a : Fin n => (a, a)) := by
                ext ⟨a, b⟩; simp [eq_comm]
              rw [h2, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_univ, Fintype.card_fin]
            omega
          rw [hdiag]; cases n with | zero => omega | succ m => simp [Nat.mul_succ]
        · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
          have hab1 : a1 ≠ b1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
          have hab2 : a2 ≠ b2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
          have hb : b1 = b2 := by
            by_contra hne
            have h := congrFun heq b1; dsimp only at h
            rw [Function.update_self, Function.update_of_ne hne] at h
            by_cases hba : b1 = a2
            · subst hba; rw [Function.update_self] at h; cases h
            · rw [Function.update_of_ne hba] at h; cases h
          subst hb
          have ha : a1 = a2 := by
            by_contra hne
            have h := congrFun heq a1; dsimp only at h
            rw [Function.update_of_ne hab1, Function.update_self, Function.update_of_ne hab1,
                Function.update_of_ne hne] at h
            cases h
          subst ha; rfl
      rw [hcard]; cases n with | zero => omega | succ m => push_cast; ring
  have hR4_nn : 0 ≤ R4 := Finset.sum_nonneg (fun e _ => by
    split_ifs
    · exact (editDist _ _ _ _ _ _).nonneg e
    · exact le_rfl)
  have hR4_le4 : R4 ≤ Ctail4 * t ^ 4 := by
    calc R4 ≤ ∑ e : Fin n → Edit, if 4 ≤ kDel e + kIns e then (editDist pd pi hpd hpi hp n).pmf e else 0 := by
          refine Finset.sum_le_sum (fun e _ => ?_)
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd h1.2 h2
          · exact (editDist _ _ _ _ _ _).nonneg e
          · exact le_rfl
      _ ≤ (3 : ℝ) ^ n * (pd + pi) ^ 4 := editDist_tail_le pd pi hpd hpi hp 4
      _ = Ctail4 * t ^ 4 := by simp only [Ctail4, pd, pi, a]; ring
  have hR4_le2 : R4 ≤ Ctail4 * t ^ 2 := by
    have ht4 : t ^ 4 ≤ t ^ 2 := by
      have : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg t]
    nlinarith [show 0 ≤ Ctail4 by positivity]
  -- `p0 ≥ 1 - n * t * a ≥ 3/4`, so `Ldist.pmf ℓ ≥ 1/2 > 0`
  have hp0_ge : 3 / 4 ≤ p0 := by
    have h1 := one_sub_pow_sub_one_abs n (a := pd + pi) (by linarith) hp
    have h2 : 1 - (n : ℝ) * (pd + pi) ≤ p0 := by
      have := (abs_le.mp h1).1; simp only [p0]; rw [sub_sub]; linarith
    have h3 : (n : ℝ) * (pd + pi) ≤ 1 / 4 := by
      have hpdpi : pd + pi = t * a := by simp only [pd, pi, a]; ring
      rw [hpdpi]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have := mul_le_mul_of_nonneg_left hta (le_of_lt hn_pos)
      have hsimp : (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 4 := by field_simp
      linarith
    linarith
  have hp11_nn : 0 ≤ p11 := by
    simp only [p11]; have : 0 ≤ 1 - pd - pi := by linarith
    exact mul_nonneg (mul_nonneg hpd hpi) (pow_nonneg this _)
  have hL_ge : 1 / 2 ≤ Ldist.pmf ℓ := by
    rw [hL_split]
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * p11 := by
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hn1) hp11_nn
    linarith
  have hL_le1 : Ldist.pmf ℓ ≤ 1 := by
    have := Finset.single_le_sum (fun k _ => Ldist.nonneg k) (Finset.mem_univ ℓ)
    linarith [Ldist.sum_one]
  have hpos : 0 < Ldist.pmf ℓ := by linarith
  rw [dif_pos hpos]
  set W := layerChannel pd pi hpd hpi hp n ℓ hpos
  -- `|Ldist.pmf ℓ - (1 - n*t*a)| ≤ CL * t^2`
  have hp11_le : p11 ≤ a ^ 2 * t ^ 2 := by
    simp only [p11, pd, pi]
    have h1 : (1 - t * d - t * i) ^ (n - 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : d * i ≤ a ^ 2 := by simp only [a]; nlinarith
    calc t * d * (t * i) * (1 - t * d - t * i) ^ (n - 2)
        ≤ t * d * (t * i) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (d * i) * t ^ 2 := by ring
      _ ≤ a ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
  have hL_approx : |Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)| ≤ CL * t ^ 2 := by
    rw [hL_split]
    have hp0_approx : |p0 - (1 - (n : ℝ) * t * a)| ≤ (n : ℝ) ^ 2 * a ^ 2 * t ^ 2 := by
      have h1 := one_sub_pow_approx n (a := pd + pi) (by linarith) hp
      have hpdpi : pd + pi = t * a := by simp only [pd, pi, a]; ring
      simpa [p0, hpdpi, sub_sub, mul_pow, mul_assoc, mul_left_comm, mul_comm] using h1
    have h11_bound : (n : ℝ) * ((n : ℝ) - 1) * p11 ≤ (n : ℝ) ^ 2 * a ^ 2 * t ^ 2 := by
      have hn1 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      calc (n : ℝ) * ((n : ℝ) - 1) * p11 ≤ (n : ℝ) ^ 2 * p11 := mul_le_mul_of_nonneg_right hn1 hp11_nn
        _ ≤ (n : ℝ) ^ 2 * (a ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_left hp11_le (by positivity)
        _ = (n : ℝ) ^ 2 * a ^ 2 * t ^ 2 := by ring
    have hnn11 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * p11 := by
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hn1) hp11_nn
    calc |p0 + (n : ℝ) * ((n : ℝ) - 1) * p11 + R4 - (1 - (n : ℝ) * t * a)|
        = |(p0 - (1 - (n : ℝ) * t * a)) + ((n : ℝ) * ((n : ℝ) - 1) * p11 + R4)| := by ring_nf
      _ ≤ |p0 - (1 - (n : ℝ) * t * a)| + |(n : ℝ) * ((n : ℝ) - 1) * p11 + R4| := abs_add_le _ _
      _ = |p0 - (1 - (n : ℝ) * t * a)| + ((n : ℝ) * ((n : ℝ) - 1) * p11 + R4) := by
          rw [abs_of_nonneg (add_nonneg hnn11 hR4_nn)]
      _ ≤ CL * t ^ 2 := by simp only [CL]; linarith only [hp0_approx, h11_bound, hR4_le2]
  -- Exact decomposition of `idsProb pd pi (List.ofFn x) (List.ofFn y)` for `y : Fin n → Bool`
  have hW_decomp : ∀ (x y : Fin n → Bool),
      idsProb pd pi (List.ofFn x) (List.ofFn y) =
        (if y = x then p0 else 0) + p11 * A_coeff n x y +
        ∑ e : Fin n → Edit,
          if (∑ j : Fin n, editLen (e j) = n) ∧ 4 ≤ kDel e + kIns e then
            (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
          else 0 := by
    intro x y
    rw [idsProb_eq_sum_editOutProb pd pi hpd hpi hp]
    have hpart : ∀ e : Fin n → Edit,
        (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) =
        (if kDel e = 0 ∧ kIns e = 0 then (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) else 0) +
        (if kDel e = 1 ∧ kIns e = 1 then (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) else 0) +
        (if (∑ j : Fin n, editLen (e j) = n) ∧ 4 ≤ kDel e + kIns e then
          (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y) else 0) := by
      intro e
      have hlen := editLenSum_eq e
      by_cases h1 : ∑ j : Fin n, editLen (e j) = n
      · have hDI : kDel e = kIns e := by omega
        by_cases hk0 : kDel e = 0
        · have hkI0 : kIns e = 0 := by omega
          have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 1) := by omega
          have hnot4 : ¬ (4 ≤ kDel e + kIns e) := by omega
          rw [if_pos ⟨hk0, hkI0⟩, if_neg hnot1, if_neg (fun h => hnot4 h.2)]; ring
        · by_cases hk1 : kDel e = 1
          · have hkI1 : kIns e = 1 := by omega
            have hnot0 : ¬ (kDel e = 0 ∧ kIns e = 0) := by omega
            have hnot4 : ¬ (4 ≤ kDel e + kIns e) := by omega
            rw [if_neg hnot0, if_pos ⟨hk1, hkI1⟩, if_neg (fun h => hnot4 h.2)]; ring
          · have h4 : 4 ≤ kDel e + kIns e := by omega
            have hnot0 : ¬ (kDel e = 0 ∧ kIns e = 0) := by omega
            have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 1) := by omega
            rw [if_neg hnot0, if_neg hnot1, if_pos ⟨h1, h4⟩]; ring
      · have hnot0 : ¬ (kDel e = 0 ∧ kIns e = 0) := fun ⟨hD, hI⟩ => h1 (by omega)
        have hnot1 : ¬ (kDel e = 1 ∧ kIns e = 1) := fun ⟨hD, hI⟩ => h1 (by omega)
        have h0 : editOutProb x e (List.ofFn y) = 0 :=
          editOutProb_eq_zero_of_len_ne x e (List.ofFn y) (by rw [List.length_ofFn]; exact h1)
        rw [h0, mul_zero, if_neg hnot0, if_neg hnot1, if_neg (fun h => h1 h.1)]; ring
    rw [Finset.sum_congr rfl (fun e _ => hpart e), Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1; congr 1
    · rw [Finset.sum_eq_single (fun _ : Fin n => Edit.K)]
      · have h00 := (kDel_zero_kIns_zero_iff (fun _ : Fin n => Edit.K)).mpr rfl
        rw [if_pos h00, editDist_pmf_eq, h00.1, h00.2, editOutProb_allK]
        have heq_iff : List.ofFn x = List.ofFn y ↔ y = x :=
          ⟨fun h => (List.ofFn_injective h).symm, fun h => by rw [h]⟩
        by_cases hyx : y = x
        · rw [if_pos (heq_iff.mpr hyx), if_pos hyx]; simp [p0]
        · rw [if_neg (fun h => hyx (heq_iff.mp h)), if_neg hyx, mul_zero]
      · intro e _ he; rw [if_neg (fun h => he ((kDel_zero_kIns_zero_iff e).mp h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- `(1, 1)` sum equals `p11 * A_coeff n x y`
      rw [← Finset.sum_filter]
      have himg : Finset.univ.filter (fun e : Fin n → Edit => kDel e = 1 ∧ kIns e = 1) =
          (Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2)).image
            (fun q => Function.update (Function.update (fun _ : Fin n => Edit.K) q.1 Edit.D) q.2 Edit.I) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, kDel_one_kIns_one_iff]
        constructor
        · rintro ⟨a, b, hab, rfl⟩; exact ⟨(a, b), hab, rfl⟩
        · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact ⟨a, b, hab, rfl⟩
      rw [himg, Finset.sum_image]
      · unfold A_coeff
        rw [Finset.mul_sum]
        have hprod : (∑ a : Fin n, p11 * ∑ b : Fin n,
              if a ≠ b then (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a b r.1 r.2 = List.ofFn y then 1 else 0 else 0) =
            ∑ q : Fin n × Fin n,
              if q.1 ≠ q.2 then p11 * ((1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x q.1 q.2 r.1 r.2 = List.ofFn y then 1 else 0) else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by split_ifs <;> ring)
        rw [hprod, ← Finset.sum_filter]
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have hab : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
        have h11 := (kDel_one_kIns_one_iff (Function.update (Function.update (fun _ : Fin n => Edit.K) q.1 Edit.D) q.2 Edit.I)).mpr ⟨q.1, q.2, hab, rfl⟩
        rw [editDist_pmf_eq, h11.1, h11.2, Nat.sub_sub, editOutProb_delIns x q.1 q.2 hab]
        simp [p11]
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have hab1 : a1 ≠ b1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hb : b1 = b2 := by
          by_contra hne
          have h := congrFun heq b1; dsimp only at h
          rw [Function.update_self, Function.update_of_ne hne] at h
          by_cases hba : b1 = a2
          · subst hba; rw [Function.update_self] at h; cases h
          · rw [Function.update_of_ne hba] at h; cases h
        subst hb
        have ha : a1 = a2 := by
          by_contra hne
          have h := congrFun heq a1; dsimp only at h
          rw [Function.update_of_ne hab1, Function.update_self, Function.update_of_ne hab1,
              Function.update_of_ne hne] at h
          cases h
        subst ha; rfl
  -- Diagonal lower bound: `1 - (W x).pmf x ≤ 2 * K_off * t^2`
  have hdiag_diff : ∀ x : Fin n → Bool,
      1 - (W x).pmf x ≤ 2 * K_off * t ^ 2 := by
    intro x
    have h1 : p0 / Ldist.pmf ℓ ≤ (W x).pmf x := by
      simp only [W, layerChannel]
      rw [hW_decomp x x, if_pos rfl]
      have hA_nn : 0 ≤ p11 * A_coeff n x x := mul_nonneg hp11_nn (A_coeff_nonneg n x x)
      have hR_nn : 0 ≤ ∑ e : Fin n → Edit,
          if (∑ j : Fin n, editLen (e j) = n) ∧ 4 ≤ kDel e + kIns e then
            (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn x)
          else 0 := Finset.sum_nonneg (fun e _ => by
            split_ifs
            · exact mul_nonneg ((editDist _ _ _ _ _ _).nonneg e) (editOutProb_nonneg x e _)
            · exact le_rfl)
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
    have h2 : 1 - p0 / Ldist.pmf ℓ = ((n : ℝ) * ((n : ℝ) - 1) * p11 + R4) / Ldist.pmf ℓ := by
      have hLne : Ldist.pmf ℓ ≠ 0 := ne_of_gt hpos
      rw [hL_split] at hLne ⊢; field_simp; ring
    have hnum : (n : ℝ) * ((n : ℝ) - 1) * p11 + R4 ≤ K_off * t ^ 2 := by
      have hn1 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      have h11 : (n : ℝ) * ((n : ℝ) - 1) * p11 ≤ (n : ℝ) ^ 2 * a ^ 2 * t ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_right hn1 hp11_nn) (by
          calc (n : ℝ) ^ 2 * p11 ≤ (n : ℝ) ^ 2 * (a ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_left hp11_le (by positivity)
            _ = (n : ℝ) ^ 2 * a ^ 2 * t ^ 2 := by ring)
      simp only [K_off]; linarith
    calc 1 - (W x).pmf x
        ≤ ((n : ℝ) * ((n : ℝ) - 1) * p11 + R4) / Ldist.pmf ℓ := by linarith
      _ ≤ (K_off * t ^ 2) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hL_ge
      _ = 2 * K_off * t ^ 2 := by ring
  -- 1. Output marginal entropy `|H_P(Y | L = n) - H(P)| ≤ C_snd * t^2` on `N_nbhd n`
  have hHY_approx : |shannonEntropy (channelJointDist P W).snd -
      shannonEntropy P| ≤ C_snd * t ^ 2 := by
    set Qy := (channelJointDist P W).snd
    have hl1 : ∑ y : Fin n → Bool, |Qy.pmf y - P.pmf y| ≤ 4 * K_off * t ^ 2 := by
      have hdiff_y : ∀ y : Fin n → Bool,
          Qy.pmf y - P.pmf y = ∑ x : Fin n → Bool, P.pmf x *
            ((W x).pmf y - if y = x then 1 else 0) := by
        intro y
        simp only [Qy, ProbDist.snd, channelJointDist]
        have hP : P.pmf y = ∑ x : Fin n → Bool, P.pmf x * (if y = x then 1 else 0) := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        conv_lhs => rw [hP]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      calc ∑ y : Fin n → Bool, |Qy.pmf y - P.pmf y|
          ≤ ∑ y : Fin n → Bool, ∑ x : Fin n → Bool, P.pmf x *
              |(W x).pmf y - if y = x then 1 else 0| := by
            refine Finset.sum_le_sum (fun y _ => ?_)
            rw [hdiff_y y]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun x _ => ?_))
            rw [abs_mul, abs_of_nonneg (P.nonneg x)]
        _ = ∑ x : Fin n → Bool, P.pmf x * ∑ y : Fin n → Bool,
              |(W x).pmf y - if y = x then 1 else 0| := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
        _ ≤ ∑ x : Fin n → Bool, P.pmf x * (4 * K_off * t ^ 2) := by
            refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg x))
            have hsum_y : ∑ y : Fin n → Bool,
                |(W x).pmf y - if y = x then 1 else 0| =
                2 * (1 - (W x).pmf x) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
              have hWx_le1 : (W x).pmf x ≤ 1 := by
                have := Finset.single_le_sum (f := fun y : Fin n → Bool => (W x).pmf y)
                  (fun y _ => (W x).nonneg y) (Finset.mem_univ x)
                linarith [(W x).sum_one]
              rw [if_pos rfl, abs_of_nonpos (by linarith)]
              have hoff : ∑ y ∈ Finset.univ.erase x,
                  |(W x).pmf y - if y = x then 1 else 0| =
                  ∑ y ∈ Finset.univ.erase x, (W x).pmf y := by
                refine Finset.sum_congr rfl (fun y hy => ?_)
                rw [if_neg (Finset.mem_erase.mp hy).1, sub_zero, abs_of_nonneg ((W x).nonneg y)]
              rw [hoff]
              have htot := (W x).sum_one
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at htot
              linarith
            rw [hsum_y]; linarith [hdiag_diff x]
        _ = 4 * K_off * t ^ 2 := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    have hQy_low : ∀ y : Fin n → Bool, c_low ≤ Qy.pmf y := by
      intro y
      have hdiff_le : |Qy.pmf y - P.pmf y| ≤ 4 * K_off * t ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun z : Fin n → Bool => |Qy.pmf z - P.pmf z|)
          (fun z _ => abs_nonneg _) (Finset.mem_univ y)) hl1
      have h4K : 4 * K_off * t ^ 2 ≤ c_low := by
        have ht2 : t ^ 2 ≤ c_low / (4 * (K_off + 1)) := by
          have hsq := Real.sq_sqrt (show 0 ≤ c_low / (4 * (K_off + 1)) by positivity)
          have ht_le2 : t ≤ t_bound2 := le_trans ht0 (le_trans (min_le_left _ _) (min_le_right _ _))
          calc t ^ 2 ≤ t_bound2 ^ 2 := pow_le_pow_left₀ (le_of_lt ht) ht_le2 2
            _ = c_low / (4 * (K_off + 1)) := hsq
        calc 4 * K_off * t ^ 2 ≤ 4 * (K_off + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
          _ ≤ 4 * (K_off + 1) * (c_low / (4 * (K_off + 1))) :=
              mul_le_mul_of_nonneg_left ht2 (by positivity)
          _ = c_low := by
              have hne : (4 * (K_off + 1)) ≠ 0 := by positivity
              exact mul_div_cancel₀ c_low hne
      have hPy : (1 / 2 : ℝ) ^ (n + 1) ≤ P.pmf y := hP y
      have hc2 : (1 / 2 : ℝ) ^ (n + 1) = 2 * c_low := by simp only [c_low]; rw [pow_succ]; ring
      have := (abs_le.mp hdiff_le).1
      linarith
    have hP_low : ∀ y : Fin n → Bool, c_low ≤ P.pmf y := by
      intro y
      have hPy := hP y
      have hc2 : (1 / 2 : ℝ) ^ (n + 1) = 2 * c_low := by simp only [c_low]; rw [pow_succ]; ring
      have hc_nn : 0 ≤ c_low := by positivity
      linarith
    have hlip := shannonEntropy_lipschitz_lower (by positivity : 0 < c_low) Qy P hQy_low hP_low
    have hL_nn : 0 ≤ L_ent := by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
    calc |shannonEntropy Qy - shannonEntropy P|
        ≤ L_ent * ∑ y : Fin n → Bool, |Qy.pmf y - P.pmf y| := hlip
      _ ≤ L_ent * (4 * K_off * t ^ 2) := mul_le_mul_of_nonneg_left hl1 hL_nn
      _ = C_snd * t ^ 2 := by simp only [C_snd]; ring
  -- 2. Conditional entropy `|H(W x) - 2*d*i*b_func n x * t^2 * log2(1/t)| ≤ C_cond * t^2`
  have hHx_approx : ∀ x : Fin n → Bool,
      |shannonEntropy (W x) -
        2 * d * i * b_func n x * t ^ 2 * Real.logb 2 (1 / t)| ≤ C_cond * t ^ 2 := by
    intro x
    unfold shannonEntropy b_func
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    -- Split `b_func n x` into `∑ y ∈ univ.erase x, A_coeff n x y`
    have hb_erase : ∑ y : Fin n → Bool, (if y ≠ x then A_coeff n x y else 0) =
        ∑ y ∈ Finset.univ.erase x, A_coeff n x y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl (fun y hy => if_pos (Finset.mem_erase.mp hy).1)
    rw [hb_erase, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    -- Diagonal term `negPLogP (W(x|x)) ≤ 2 * (1 - W(x|x)) ≤ 4 * K_off * t^2 = C_cond_diag * t^2`
    have hdiag_ent : |negPLogP ((W x).pmf x)| ≤ C_cond_diag * t ^ 2 := by
      have hWx_le1 : (W x).pmf x ≤ 1 := by
        have := Finset.single_le_sum (f := fun y : Fin n → Bool => (W x).pmf y)
          (fun y _ => (W x).nonneg y) (Finset.mem_univ x)
        linarith [(W x).sum_one]
      have hnn := negPLogP_nonneg hWx_le1
      rw [abs_of_nonneg hnn]
      have h1 := negPLogP_one_sub_le (u := 1 - (W x).pmf x)
        (by linarith) (by linarith [(W x).nonneg x])
      simp only [sub_sub_cancel] at h1
      linarith [hdiag_diff x]
    -- Off-diagonal terms `y ≠ x`: each has error `≤ C_cond_off * t^2`
    have hoff_ent : ∀ y ∈ Finset.univ.erase x,
        |negPLogP ((W x).pmf y) -
          2 * d * i * A_coeff n x y * t ^ 2 * Real.logb 2 (1 / t)| ≤ C_cond_off * t ^ 2 := by
      intro y hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      set q := (W x).pmf y
      have hq_nn : 0 ≤ q := (W x).nonneg y
      set R4xy := ∑ e : Fin n → Edit,
        if (∑ j : Fin n, editLen (e j) = n) ∧ 4 ≤ kDel e + kIns e then
          (editDist pd pi hpd hpi hp n).pmf e * editOutProb x e (List.ofFn y)
        else 0
      have hR4xy_nn : 0 ≤ R4xy := Finset.sum_nonneg (fun e _ => by
        split_ifs
        · exact mul_nonneg ((editDist _ _ _ _ _ _).nonneg e) (editOutProb_nonneg x e _)
        · exact le_rfl)
      have hR4xy_le : R4xy ≤ R4 := by
        refine Finset.sum_le_sum (fun e _ => ?_)
        split_ifs with h
        · have hprob_le1 : editOutProb x e (List.ofFn y) ≤ 1 := by
            have h1 := sum_editOutProb_eq_one x e ℓ h.1
            have h2 := Finset.single_le_sum (fun z _ => editOutProb_nonneg x e (List.ofFn z)) (Finset.mem_univ y)
            linarith
          exact mul_le_of_le_one_right ((editDist _ _ _ _ _ _).nonneg e) hprob_le1
        · exact le_rfl
      have hq_eq : q = (p11 / Ldist.pmf ℓ) * A_coeff n x y + R4xy / Ldist.pmf ℓ := by
        simp only [q, W, layerChannel]
        rw [hW_decomp x y, if_neg hyx, zero_add, add_div, mul_div_right_comm]
      by_cases hzero : d * i * A_coeff n x y = 0
      · -- Case `d * i * A_coeff n x y = 0`: `q = R4xy / L_n ≤ 2 * Ctail4 * t^4`, so `negPLogP q ≤ 4 √q = O(t^2)`!
        have hterm0 : 2 * d * i * A_coeff n x y * t ^ 2 * Real.logb 2 (1 / t) = 0 := by
          calc 2 * d * i * A_coeff n x y * t ^ 2 * Real.logb 2 (1 / t)
              = 2 * (d * i * A_coeff n x y) * t ^ 2 * Real.logb 2 (1 / t) := by ring
            _ = 0 := by rw [hzero]; ring
        rw [hterm0, sub_zero]
        have hq_le : q ≤ 2 * Ctail4 * t ^ 4 := by
          have hp11A : p11 * A_coeff n x y = 0 := by
            calc p11 * A_coeff n x y = (d * i * A_coeff n x y) * t ^ 2 * (1 - pd - pi) ^ (n - 2) := by
                  simp only [p11, pd, pi]; ring
              _ = 0 := by rw [hzero]; ring
          rw [hq_eq, div_mul_eq_mul_div, hp11A, zero_div, zero_add]
          calc R4xy / Ldist.pmf ℓ ≤ R4 / Ldist.pmf ℓ := div_le_div_of_nonneg_right hR4xy_le (le_of_lt hpos)
            _ ≤ (Ctail4 * t ^ 4) / (1 / 2) := div_le_div₀ (by positivity) hR4_le4 (by norm_num) hL_ge
            _ = 2 * Ctail4 * t ^ 4 := by ring
        have hq_le1 : q ≤ 1 := by
          have := Finset.single_le_sum (f := fun z : Fin n → Bool => (W x).pmf z)
            (fun z _ => (W x).nonneg z) (Finset.mem_univ y)
          linarith [(W x).sum_one]
        rw [abs_of_nonneg (negPLogP_nonneg hq_le1)]
        calc negPLogP q ≤ 4 * Real.sqrt q := negPLogP_le_four_sqrt hq_nn
          _ ≤ 4 * Real.sqrt (2 * Ctail4 * t ^ 4) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq_le) (by norm_num)
          _ = 4 * (Real.sqrt (2 * Ctail4) * Real.sqrt ((t ^ 2) ^ 2)) := by
              rw [show 2 * Ctail4 * t ^ 4 = (2 * Ctail4) * (t ^ 2) ^ 2 by ring, Real.sqrt_mul (by positivity)]
          _ = 4 * Real.sqrt (2 * Ctail4) * t ^ 2 := by rw [Real.sqrt_sq (sq_nonneg t)]; ring
          _ ≤ C_cond_off * t ^ 2 := by
              have hC : 4 * Real.sqrt (2 * Ctail4) ≤ C_cond_off := by
                simp only [C_cond_off]; linarith [show 0 ≤ 8 * (d * i * (n : ℝ) ^ 2 * (4 * (n : ℝ) * a + 2 * CL) + 2 * Ctail4) +
                  3 * d * i * (n : ℝ) ^ 2 * (2 + |Real.logb 2 (d * i / 4)| + |Real.logb 2 (d * i * (n : ℝ) ^ 2)|) by positivity]
              exact mul_le_mul_of_nonneg_right hC (sq_nonneg t)
      · -- Case `d * i * A_coeff n x y > 0`: `A_coeff n x y ≥ 1/4` and `d * i > 0`!
        have hdi_pos : 0 < d * i := by
          by_contra hle; push Not at hle
          have : d * i = 0 := le_antisymm hle (mul_nonneg hd hi)
          exact hzero (by rw [this, zero_mul])
        have hA_pos : 0 < A_coeff n x y := by
          by_contra hle; push Not at hle
          have : A_coeff n x y = 0 := le_antisymm hle (A_coeff_nonneg n x y)
          exact hzero (by rw [this, mul_zero])
        -- `A_coeff n x y` is a sum of multiples of `1/4`, so `A_coeff n x y > 0 → 1/4 ≤ A_coeff n x y`!
        have hA_ge : (1 / 4 : ℝ) ≤ A_coeff n x y := by
          unfold A_coeff at hA_pos ⊢
          -- Exists `a0 ≠ b0` and `r0` with `delInsOutList x a0 b0 r0.1 r0.2 = List.ofFn y`
          have hex : ∃ a0 : Fin n, ∃ b0 : Fin n, a0 ≠ b0 ∧
              ∃ r0 : Bool × Bool, delInsOutList x a0 b0 r0.1 r0.2 = List.ofFn y := by
            by_contra hall; push Not at hall
            have hsum0 : (∑ a0 : Fin n, ∑ b0 : Fin n,
                if a0 ≠ b0 then (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a0 b0 r.1 r.2 = List.ofFn y then 1 else 0 else 0) = 0 := by
              refine Finset.sum_eq_zero (fun a0 _ => Finset.sum_eq_zero (fun b0 _ => ?_))
              split_ifs with hab
              · rw [Finset.sum_eq_zero (fun r _ => if_neg (hall a0 b0 hab r)), mul_zero]
              · rfl
            linarith
          rcases hex with ⟨a0, b0, hab0, r0, hr0⟩
          have h1 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * ∑ r : Bool × Bool,
              if delInsOutList x a0 b0 r.1 r.2 = List.ofFn y then 1 else 0 := by
            have hs := Finset.single_le_sum
              (f := fun r : Bool × Bool => if delInsOutList x a0 b0 r.1 r.2 = List.ofFn y then (1 : ℝ) else 0)
              (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ r0)
            rw [if_pos hr0] at hs; linarith
          have h2 := Finset.single_le_sum
            (f := fun b0' : Fin n => if a0 ≠ b0' then (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a0 b0' r.1 r.2 = List.ofFn y then 1 else 0 else 0)
            (fun b0' _ => by split_ifs; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)); exact le_rfl)
            (Finset.mem_univ b0)
          rw [if_pos hab0] at h2
          have h3 := Finset.single_le_sum
            (f := fun a0' : Fin n => ∑ b0' : Fin n, if a0' ≠ b0' then (1 / 4 : ℝ) * ∑ r : Bool × Bool, if delInsOutList x a0' b0' r.1 r.2 = List.ofFn y then 1 else 0 else 0)
            (fun a0' _ => Finset.sum_nonneg (fun b0' _ => by split_ifs; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)); exact le_rfl))
            (Finset.mem_univ a0)
          linarith
        have hA_le : A_coeff n x y ≤ (n : ℝ) ^ 2 := by
          have h1 := Finset.single_le_sum (fun z _ => A_coeff_nonneg n x z) (Finset.mem_univ y)
          rw [sum_A_coeff] at h1
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith only [h1, hn0]
        -- Ratio `(1 - pd - pi)^(n-2) / L_n` is in `[1/2, 2]` and `|ratio - 1| ≤ (3 n a + 2 CL) * t`
        have hrat_ge : (1 / 2 : ℝ) ≤ (1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ := by
          have hnum_ge : (1 / 2 : ℝ) ≤ (1 - pd - pi) ^ (n - 2) := by
            have h1 := one_sub_pow_sub_one_abs (n - 2) (a := pd + pi) (by linarith) hp
            have h2 : 1 - ((n - 2 : ℕ) : ℝ) * (pd + pi) ≤ (1 - pd - pi) ^ (n - 2) := by
              have h1' := (abs_le.mp h1).1
              rw [sub_sub]
              linarith only [h1']
            have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
            have hpdpi : pd + pi = t * a := by simp only [pd, pi, a]; ring
            have h3 : (n : ℝ) * (t * a) ≤ 1 / 4 := by
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have := mul_le_mul_of_nonneg_left hta (le_of_lt hn_pos)
              have hsimp : (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 4 := by field_simp
              linarith
            nlinarith [show 0 ≤ t * a by positivity]
          calc (1 / 2 : ℝ) = (1 / 2 : ℝ) / 1 := by ring
            _ ≤ (1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ :=
                div_le_div₀ (by positivity) hnum_ge hpos hL_le1
        have hrat_le : (1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ ≤ 2 := by
          have hnum_le : (1 - pd - pi) ^ (n - 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          calc (1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ ≤ 1 / (1 / 2) :=
                div_le_div₀ (by norm_num) hnum_le (by norm_num) hL_ge
            _ = 2 := by ring
        have hrat_diff : |(1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ - 1| ≤ (4 * (n : ℝ) * a + 2 * CL) * t := by
          have h1 : (1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ - 1 =
              (((1 - pd - pi) ^ (n - 2) - 1) - (Ldist.pmf ℓ - 1)) / Ldist.pmf ℓ := by
            have hLne : Ldist.pmf ℓ ≠ 0 := ne_of_gt hpos
            field_simp [hLne]; ring
          rw [h1, abs_div, abs_of_pos hpos]
          have ha1 : |(1 - pd - pi) ^ (n - 2) - 1| ≤ (n : ℝ) * a * t := by
            have h := one_sub_pow_sub_one_abs (n - 2) (a := pd + pi) (by linarith) hp
            have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
            have hpdpi : pd + pi = t * a := by simp only [pd, pi, a]; ring
            rw [sub_sub]
            calc |(1 - (pd + pi)) ^ (n - 2) - 1| ≤ ((n - 2 : ℕ) : ℝ) * (pd + pi) := h
              _ ≤ (n : ℝ) * (t * a) := by rw [hpdpi]; exact mul_le_mul_of_nonneg_right hn2_le (by positivity)
              _ = (n : ℝ) * a * t := by ring
          have ha2 : |Ldist.pmf ℓ - 1| ≤ ((n : ℝ) * a + CL) * t := by
            have hCL_nn : 0 ≤ CL := by simp only [CL]; positivity
            have ht2_le : t ^ 2 ≤ t := by nlinarith only [ht, ht1]
            have hnta_nn : 0 ≤ (n : ℝ) * t * a := by positivity
            calc |Ldist.pmf ℓ - 1| = |(Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) - (n : ℝ) * t * a| := by ring_nf
              _ ≤ |Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)| + |(n : ℝ) * t * a| := abs_sub _ _
              _ ≤ CL * t ^ 2 + (n : ℝ) * t * a := by
                  rw [abs_of_nonneg hnta_nn]; linarith only [hL_approx]
              _ ≤ CL * t + (n : ℝ) * t * a := by
                  linarith only [mul_le_mul_of_nonneg_left ht2_le hCL_nn]
              _ = ((n : ℝ) * a + CL) * t := by ring
          have hnum : |((1 - pd - pi) ^ (n - 2) - 1) - (Ldist.pmf ℓ - 1)| ≤
              (2 * (n : ℝ) * a + CL) * t := by
            calc |((1 - pd - pi) ^ (n - 2) - 1) - (Ldist.pmf ℓ - 1)|
                ≤ |(1 - pd - pi) ^ (n - 2) - 1| + |Ldist.pmf ℓ - 1| := abs_sub _ _
              _ ≤ (n : ℝ) * a * t + ((n : ℝ) * a + CL) * t := by linarith
              _ = (2 * (n : ℝ) * a + CL) * t := by ring
          calc |((1 - pd - pi) ^ (n - 2) - 1) - (Ldist.pmf ℓ - 1)| / Ldist.pmf ℓ
              ≤ ((2 * (n : ℝ) * a + CL) * t) / (1 / 2) :=
                div_le_div₀ (by positivity) hnum (by norm_num) hL_ge
            _ = (4 * (n : ℝ) * a + 2 * CL) * t := by ring
        set q0 : ℝ := d * i * A_coeff n x y * t ^ 2
        have hq0_pos : 0 < q0 := by positivity
        have hq_sub : q - q0 = q0 * ((1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ - 1) + R4xy / Ldist.pmf ℓ := by
          rw [hq_eq]
          simp only [q0, p11, pd, pi]
          have hLne : Ldist.pmf ℓ ≠ 0 := ne_of_gt hpos
          field_simp; ring
        have hR4xy_div_le : R4xy / Ldist.pmf ℓ ≤ 2 * Ctail4 * t ^ 4 := by
          calc R4xy / Ldist.pmf ℓ ≤ R4 / Ldist.pmf ℓ := div_le_div_of_nonneg_right hR4xy_le (le_of_lt hpos)
            _ ≤ (Ctail4 * t ^ 4) / (1 / 2) := div_le_div₀ (by positivity) hR4_le4 (by norm_num) hL_ge
            _ = 2 * Ctail4 * t ^ 4 := by ring
        have hq_ge : (1 / 2 : ℝ) * q0 ≤ q := by
          have h1 : (1 / 2 : ℝ) * q0 ≤ q0 * ((1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ) := by
            rw [mul_comm (1 / 2 : ℝ) q0]
            exact mul_le_mul_of_nonneg_left hrat_ge (le_of_lt hq0_pos)
          have h2 : 0 ≤ R4xy / Ldist.pmf ℓ := div_nonneg hR4xy_nn (le_of_lt hpos)
          linarith only [hq_sub, h1, h2]
        have hq_pos : 0 < q := by linarith only [hq0_pos, hq_ge]
        have hq_le : q ≤ 3 * q0 := by
          have h1 : q0 * ((1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ) ≤ 2 * q0 := by
            rw [mul_comm (2 : ℝ) q0]
            exact mul_le_mul_of_nonneg_left hrat_le (le_of_lt hq0_pos)
          have h2 : 2 * Ctail4 * t ^ 4 ≤ q0 := by
            have ht_le3 : t ≤ t_bound3 := le_trans ht0 (min_le_right _ _)
            have ht3_eq : t_bound3 = Real.sqrt ((d * i) / (32 * (Ctail4 + 1))) := dif_pos hdi_pos
            have ht2 : t ^ 2 ≤ (d * i) / (32 * (Ctail4 + 1)) := by
              have hsq := Real.sq_sqrt (show 0 ≤ (d * i) / (32 * (Ctail4 + 1)) by positivity)
              calc t ^ 2 ≤ t_bound3 ^ 2 := pow_le_pow_left₀ (le_of_lt ht) ht_le3 2
                _ = (d * i) / (32 * (Ctail4 + 1)) := by rw [ht3_eq, hsq]
            have h3 : 2 * Ctail4 * t ^ 2 ≤ d * i / 16 := by
              have hne : Ctail4 + 1 ≠ 0 := by positivity
              calc 2 * Ctail4 * t ^ 2 ≤ 2 * (Ctail4 + 1) * t ^ 2 := by
                    nlinarith only [sq_nonneg t]
                _ ≤ 2 * (Ctail4 + 1) * ((d * i) / (32 * (Ctail4 + 1))) :=
                    mul_le_mul_of_nonneg_left ht2 (by positivity)
                _ = d * i / 16 := by field_simp [hne]; ring
            have h4 : (d * i / 16) * t ^ 2 ≤ q0 := by
              have hA16 : (1 / 16 : ℝ) ≤ A_coeff n x y := by linarith only [hA_ge]
              have hdit2 : 0 ≤ d * i * t ^ 2 := by positivity
              calc (d * i / 16) * t ^ 2 = (d * i * t ^ 2) * (1 / 16) := by ring
                _ ≤ (d * i * t ^ 2) * A_coeff n x y := mul_le_mul_of_nonneg_left hA16 hdit2
                _ = q0 := by simp only [q0]; ring
            have hmul := mul_le_mul_of_nonneg_right h3 (sq_nonneg t)
            calc 2 * Ctail4 * t ^ 4 = (2 * Ctail4 * t ^ 2) * t ^ 2 := by ring
              _ ≤ (d * i / 16) * t ^ 2 := hmul
              _ ≤ q0 := h4
          linarith only [hq_sub, hR4xy_div_le, h1, h2]
        have hq_diff : |q - q0| ≤ (d * i * (n : ℝ) ^ 2 * (4 * (n : ℝ) * a + 2 * CL) + 2 * Ctail4) * t ^ 3 := by
          rw [hq_sub]
          calc |q0 * ((1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ - 1) + R4xy / Ldist.pmf ℓ|
              ≤ |q0 * ((1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ - 1)| + |R4xy / Ldist.pmf ℓ| := abs_add_le _ _
            _ = q0 * |(1 - pd - pi) ^ (n - 2) / Ldist.pmf ℓ - 1| + R4xy / Ldist.pmf ℓ := by
                rw [abs_mul, abs_of_pos hq0_pos, abs_of_nonneg (div_nonneg hR4xy_nn (le_of_lt hpos))]
            _ ≤ (d * i * (n : ℝ) ^ 2 * t ^ 2) * ((4 * (n : ℝ) * a + 2 * CL) * t) + 2 * Ctail4 * t ^ 4 := by
                have hq0_le : q0 ≤ d * i * (n : ℝ) ^ 2 * t ^ 2 := by
                  have hdit2 : 0 ≤ d * i * t ^ 2 := by positivity
                  calc q0 = (d * i * t ^ 2) * A_coeff n x y := by simp only [q0]; ring
                    _ ≤ (d * i * t ^ 2) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hA_le hdit2
                    _ = d * i * (n : ℝ) ^ 2 * t ^ 2 := by ring
                have hmul := mul_le_mul hq0_le hrat_diff (abs_nonneg _) (by positivity)
                linarith only [hmul, hR4xy_div_le]
            _ ≤ (d * i * (n : ℝ) ^ 2 * (4 * (n : ℝ) * a + 2 * CL) + 2 * Ctail4) * t ^ 3 := by
                have ht43 : t ^ 4 ≤ t ^ 3 := by
                  have ht3_nn : 0 ≤ t ^ 3 := by positivity
                  calc t ^ 4 = t ^ 3 * t := by ring
                    _ ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 ht3_nn
                    _ = t ^ 3 := by ring
                have h2c : 2 * Ctail4 * t ^ 4 ≤ 2 * Ctail4 * t ^ 3 :=
                  mul_le_mul_of_nonneg_left ht43 (by positivity)
                linarith only [h2c]
        -- Expand `negPLogP q = q * Real.logb 2 (1 / q)`
        have hneg_eq : negPLogP q = q * (2 * Real.logb 2 (1 / t) - Real.logb 2 (d * i * A_coeff n x y) - Real.logb 2 (q / q0)) := by
          unfold negPLogP
          rw [if_neg (not_le.mpr hq_pos), log2_eq_logb]
          have hq_prod : q = (d * i * A_coeff n x y) * (q / q0) * t ^ 2 := by
            have hq0_ne : q0 ≠ 0 := ne_of_gt hq0_pos
            have h1 : (d * i * A_coeff n x y) * (q / q0) * t ^ 2 = (q0 * q) / q0 := by
              simp only [q0]; ring
            rw [h1, mul_div_cancel_left₀ q hq0_ne]
          have hlog : Real.logb 2 q = Real.logb 2 (d * i * A_coeff n x y) + Real.logb 2 (q / q0) - 2 * Real.logb 2 (1 / t) := by
            conv_lhs => rw [hq_prod]
            rw [Real.logb_mul (by positivity) (by positivity),
                Real.logb_mul (by positivity) (by positivity),
                Real.logb_pow, one_div, Real.logb_inv]
            ring
          rw [hlog]; ring
        have hdecomp : negPLogP q - 2 * d * i * A_coeff n x y * t ^ 2 * Real.logb 2 (1 / t) =
            (q - q0) * (2 * Real.logb 2 (1 / t)) - q * Real.logb 2 (d * i * A_coeff n x y) - q * Real.logb 2 (q / q0) := by
          rw [hneg_eq]; simp only [q0]; ring
        rw [hdecomp]
        have hterm1 : |(q - q0) * (2 * Real.logb 2 (1 / t))| ≤
            8 * (d * i * (n : ℝ) ^ 2 * (4 * (n : ℝ) * a + 2 * CL) + 2 * Ctail4) * t ^ 2 := by
          have hlog_nn : 0 ≤ Real.logb 2 (1 / t) := by
            apply Real.logb_nonneg (by norm_num)
            rw [one_le_div ht]; exact ht1
          rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hlog_nn)]
          have htlog : t * Real.logb 2 (1 / t) ≤ 4 := mul_logb_inv_le_four ht ht1
          calc |q - q0| * (2 * Real.logb 2 (1 / t))
              ≤ ((d * i * (n : ℝ) ^ 2 * (4 * (n : ℝ) * a + 2 * CL) + 2 * Ctail4) * t ^ 3) * (2 * Real.logb 2 (1 / t)) :=
                mul_le_mul_of_nonneg_right hq_diff (mul_nonneg (by norm_num) hlog_nn)
            _ = 2 * (d * i * (n : ℝ) ^ 2 * (4 * (n : ℝ) * a + 2 * CL) + 2 * Ctail4) * t ^ 2 * (t * Real.logb 2 (1 / t)) := by ring
            _ ≤ 2 * (d * i * (n : ℝ) ^ 2 * (4 * (n : ℝ) * a + 2 * CL) + 2 * Ctail4) * t ^ 2 * 4 :=
                mul_le_mul_of_nonneg_left htlog (by positivity)
            _ = 8 * (d * i * (n : ℝ) ^ 2 * (4 * (n : ℝ) * a + 2 * CL) + 2 * Ctail4) * t ^ 2 := by ring
        have hterm2 : |q * Real.logb 2 (d * i * A_coeff n x y)| ≤
            3 * d * i * (n : ℝ) ^ 2 * (|Real.logb 2 (d * i / 4)| + |Real.logb 2 (d * i * (n : ℝ) ^ 2)|) * t ^ 2 := by
          rw [abs_mul, abs_of_pos hq_pos]
          have hlog_abs : |Real.logb 2 (d * i * A_coeff n x y)| ≤
              |Real.logb 2 (d * i / 4)| + |Real.logb 2 (d * i * (n : ℝ) ^ 2)| := by
            have hlow : Real.logb 2 (d * i / 4) ≤ Real.logb 2 (d * i * A_coeff n x y) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity)
                (by have h1 := mul_le_mul_of_nonneg_left hA_ge (le_of_lt hdi_pos); linarith only [h1])
            have hhigh : Real.logb 2 (d * i * A_coeff n x y) ≤ Real.logb 2 (d * i * (n : ℝ) ^ 2) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hA_le (le_of_lt hdi_pos))
            rw [abs_le]
            constructor
            · linarith only [hlow, neg_abs_le (Real.logb 2 (d * i / 4)), abs_nonneg (Real.logb 2 (d * i * (n : ℝ) ^ 2))]
            · linarith only [hhigh, le_abs_self (Real.logb 2 (d * i * (n : ℝ) ^ 2)), abs_nonneg (Real.logb 2 (d * i / 4))]
          have hq_bound : q ≤ 3 * d * i * (n : ℝ) ^ 2 * t ^ 2 := by
            have h3q : 3 * q0 ≤ 3 * (d * i * (n : ℝ) ^ 2 * t ^ 2) := by
              have hdit2 : 0 ≤ 3 * (d * i * t ^ 2) := by positivity
              calc 3 * q0 = 3 * (d * i * t ^ 2) * A_coeff n x y := by simp only [q0]; ring
                _ ≤ 3 * (d * i * t ^ 2) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hA_le hdit2
                _ = 3 * (d * i * (n : ℝ) ^ 2 * t ^ 2) := by ring
            calc q ≤ 3 * q0 := hq_le
              _ ≤ 3 * (d * i * (n : ℝ) ^ 2 * t ^ 2) := h3q
              _ = 3 * d * i * (n : ℝ) ^ 2 * t ^ 2 := by ring
          calc q * |Real.logb 2 (d * i * A_coeff n x y)|
              ≤ (3 * d * i * (n : ℝ) ^ 2 * t ^ 2) * (|Real.logb 2 (d * i / 4)| + |Real.logb 2 (d * i * (n : ℝ) ^ 2)|) :=
                mul_le_mul hq_bound hlog_abs (abs_nonneg _) (by positivity)
            _ = 3 * d * i * (n : ℝ) ^ 2 * (|Real.logb 2 (d * i / 4)| + |Real.logb 2 (d * i * (n : ℝ) ^ 2)|) * t ^ 2 := by ring
        have hterm3 : |q * Real.logb 2 (q / q0)| ≤ 3 * d * i * (n : ℝ) ^ 2 * 2 * t ^ 2 := by
          rw [abs_mul, abs_of_pos hq_pos]
          have hlog_abs : |Real.logb 2 (q / q0)| ≤ 2 := by
            have hlow : -1 ≤ Real.logb 2 (q / q0) := by
              have h1 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
                rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
              rw [← h1]
              exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by rw [le_div_iff₀ hq0_pos]; linarith)
            have hhigh : Real.logb 2 (q / q0) ≤ 2 := by
              have h1 : Real.logb 2 (4 : ℝ) = 2 := by
                have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
                rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
                simp
              calc Real.logb 2 (q / q0) ≤ Real.logb 2 (4 : ℝ) :=
                    Real.logb_le_logb_of_le (by norm_num) (div_pos hq_pos hq0_pos)
                      (by rw [div_le_iff₀ hq0_pos]; linarith only [hq_le, hq0_pos])
                _ = 2 := h1
            rw [abs_le]; constructor <;> linarith only [hlow, hhigh]
          have hq_bound : q ≤ 3 * d * i * (n : ℝ) ^ 2 * t ^ 2 := by
            have h3q : 3 * q0 ≤ 3 * (d * i * (n : ℝ) ^ 2 * t ^ 2) := by
              have hdit2 : 0 ≤ 3 * (d * i * t ^ 2) := by positivity
              calc 3 * q0 = 3 * (d * i * t ^ 2) * A_coeff n x y := by simp only [q0]; ring
                _ ≤ 3 * (d * i * t ^ 2) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hA_le hdit2
                _ = 3 * (d * i * (n : ℝ) ^ 2 * t ^ 2) := by ring
            calc q ≤ 3 * q0 := hq_le
              _ ≤ 3 * (d * i * (n : ℝ) ^ 2 * t ^ 2) := h3q
              _ = 3 * d * i * (n : ℝ) ^ 2 * t ^ 2 := by ring
          calc q * |Real.logb 2 (q / q0)|
              ≤ (3 * d * i * (n : ℝ) ^ 2 * t ^ 2) * 2 :=
                mul_le_mul hq_bound hlog_abs (abs_nonneg _) (by positivity)
            _ = 3 * d * i * (n : ℝ) ^ 2 * 2 * t ^ 2 := by ring
        calc |(q - q0) * (2 * Real.logb 2 (1 / t)) - q * Real.logb 2 (d * i * A_coeff n x y) - q * Real.logb 2 (q / q0)|
            ≤ |(q - q0) * (2 * Real.logb 2 (1 / t)) - q * Real.logb 2 (d * i * A_coeff n x y)| +
              |q * Real.logb 2 (q / q0)| := abs_sub _ _
          _ ≤ |(q - q0) * (2 * Real.logb 2 (1 / t))| + |q * Real.logb 2 (d * i * A_coeff n x y)| +
              |q * Real.logb 2 (q / q0)| := by linarith [abs_sub ((q - q0) * (2 * Real.logb 2 (1 / t))) (q * Real.logb 2 (d * i * A_coeff n x y))]
          _ ≤ C_cond_off * t ^ 2 := by
              have hsq : 0 ≤ 4 * Real.sqrt (2 * Ctail4) * t ^ 2 := by positivity
              simp only [C_cond_off]; linarith
    -- Combine diagonal + off-diagonal for `hHx_approx`
    have hdiff_eq :
        negPLogP ((W x).pmf x) +
          ∑ y ∈ Finset.univ.erase x, negPLogP ((W x).pmf y) -
        ∑ y ∈ Finset.univ.erase x, 2 * d * i * A_coeff n x y * t ^ 2 * Real.logb 2 (1 / t) =
        negPLogP ((W x).pmf x) +
          ∑ y ∈ Finset.univ.erase x,
            (negPLogP ((W x).pmf y) -
              2 * d * i * A_coeff n x y * t ^ 2 * Real.logb 2 (1 / t)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdiff_eq]
    calc |negPLogP ((W x).pmf x) +
            ∑ y ∈ Finset.univ.erase x, (negPLogP ((W x).pmf y) -
              2 * d * i * A_coeff n x y * t ^ 2 * Real.logb 2 (1 / t))|
        ≤ |negPLogP ((W x).pmf x)| +
          |∑ y ∈ Finset.univ.erase x, (negPLogP ((W x).pmf y) -
            2 * d * i * A_coeff n x y * t ^ 2 * Real.logb 2 (1 / t))| := abs_add_le _ _
      _ ≤ C_cond_diag * t ^ 2 + ∑ y ∈ Finset.univ.erase x, C_cond_off * t ^ 2 := by
          have hsum := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hoff_ent)
          linarith
      _ ≤ C_cond_diag * t ^ 2 + (2 : ℝ) ^ n * (C_cond_off * t ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase x).card : ℝ) ≤ (2 : ℝ) ^ n := by
            have h1 : (Finset.univ.erase x).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
              Finset.card_le_card (Finset.erase_subset _ _)
            have h2 : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
              simp [Fintype.card_pi, Fintype.card_bool]
            exact_mod_cast (h2 ▸ h1)
          have hnn : 0 ≤ C_cond_off * t ^ 2 := by positivity
          linarith [mul_le_mul_of_nonneg_right hcard hnn]
      _ = C_cond * t ^ 2 := by simp only [C_cond]; ring
  -- 3. Combine `hHY_approx`, `hHx_approx`, and `hL_approx`!
  set MI_n := mutualInfo (channelJointDist P W)
  set Qy := (channelJointDist P W).snd
  set Hcond := ∑ x : Fin n → Bool, P.pmf x * shannonEntropy (W x)
  have hMI_eq : MI_n = shannonEntropy Qy - Hcond := mutualInfo_channelJoint P W
  set E_b : ℝ := ∑ x : Fin n → Bool, P.pmf x * b_func n x
  have hHcond_approx : |Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)| ≤ C_cond * t ^ 2 := by
    have hrewrite : Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t) =
        ∑ x : Fin n → Bool, P.pmf x *
          (shannonEntropy (W x) -
            2 * d * i * b_func n x * t ^ 2 * Real.logb 2 (1 / t)) := by
      simp only [Hcond, E_b, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [hrewrite]
    calc |∑ x : Fin n → Bool, P.pmf x *
            (shannonEntropy (W x) -
              2 * d * i * b_func n x * t ^ 2 * Real.logb 2 (1 / t))|
        ≤ ∑ x : Fin n → Bool, |P.pmf x *
            (shannonEntropy (W x) -
              2 * d * i * b_func n x * t ^ 2 * Real.logb 2 (1 / t))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Fin n → Bool, P.pmf x *
            |shannonEntropy (W x) -
              2 * d * i * b_func n x * t ^ 2 * Real.logb 2 (1 / t)| := by
          refine Finset.sum_congr rfl (fun x _ => by rw [abs_mul, abs_of_nonneg (P.nonneg x)])
      _ ≤ ∑ x : Fin n → Bool, P.pmf x * (C_cond * t ^ 2) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hHx_approx x) (P.nonneg x))
      _ = C_cond * t ^ 2 := by rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hHP_le : |shannonEntropy P| ≤ (n : ℝ) := by
    rw [abs_of_nonneg (shannonEntropy_nonneg P)]
    have hcard := shannonEntropy_le_log2_card P
    rw [log2_eq_logb] at hcard
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcard
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hcard
    exact hcard
  have hEb_le : |E_b| ≤ (n : ℝ) ^ 2 := by
    have hnn : 0 ≤ E_b := Finset.sum_nonneg (fun x _ => mul_nonneg (P.nonneg x)
      (Finset.sum_nonneg (fun y _ => by split_ifs; exact A_coeff_nonneg n x y; exact le_rfl)))
    rw [abs_of_nonneg hnn]
    calc E_b ≤ ∑ x : Fin n → Bool, P.pmf x * (n : ℝ) ^ 2 := by
          refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg x))
          unfold b_func
          calc ∑ y : Fin n → Bool, (if y ≠ x then A_coeff n x y else 0)
              ≤ ∑ y : Fin n → Bool, A_coeff n x y :=
                Finset.sum_le_sum (fun y _ => by split_ifs; exact le_rfl; exact A_coeff_nonneg n x y)
            _ = (n : ℝ) * ((n : ℝ) - 1) := sum_A_coeff n x
            _ ≤ (n : ℝ) ^ 2 := by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      _ = (n : ℝ) ^ 2 := by rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hL_sub1 : |Ldist.pmf ℓ - 1| ≤ ((n : ℝ) * a + CL) * t := by
    have hnta_nn : 0 ≤ (n : ℝ) * t * a := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt ht)) ha_nn
    have hCL_nn : 0 ≤ CL := by simp only [CL]; positivity
    have ht2_le : t ^ 2 ≤ t := by nlinarith only [ht, ht1]
    calc |Ldist.pmf ℓ - 1| = |(Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) - (n : ℝ) * t * a| := by ring_nf
      _ ≤ |Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)| + |(n : ℝ) * t * a| := abs_sub _ _
      _ ≤ CL * t ^ 2 + (n : ℝ) * t * a := by rw [abs_of_nonneg hnta_nn]; linarith only [hL_approx]
      _ ≤ CL * t + (n : ℝ) * t * a := by linarith only [mul_le_mul_of_nonneg_left ht2_le hCL_nn]
      _ = ((n : ℝ) * a + CL) * t := by ring
  have hlog_nn : 0 ≤ Real.logb 2 (1 / t) := by
    apply Real.logb_nonneg (by norm_num); rw [one_le_div ht]; exact ht1
  have htlog : t * Real.logb 2 (1 / t) ≤ 4 := mul_logb_inv_le_four ht ht1
  have hfinal_eq : Ldist.pmf ℓ * MI_n -
      ((1 - (n : ℝ) * t * a) * shannonEntropy P - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)) =
      (Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) * shannonEntropy P +
      Ldist.pmf ℓ * (shannonEntropy Qy - shannonEntropy P) -
      Ldist.pmf ℓ * (Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)) -
      (Ldist.pmf ℓ - 1) * (2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)) := by
    rw [hMI_eq]; ring
  change |Ldist.pmf ℓ * MI_n -
      ((1 - (n : ℝ) * t * a) * shannonEntropy P - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))| ≤ _
  rw [hfinal_eq]
  have hb1 : |(Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) * shannonEntropy P| ≤ CL * (n : ℝ) * t ^ 2 := by
    rw [abs_mul]
    calc |Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)| * |shannonEntropy P|
        ≤ (CL * t ^ 2) * (n : ℝ) := mul_le_mul hL_approx hHP_le (abs_nonneg _) (by positivity)
      _ = CL * (n : ℝ) * t ^ 2 := by ring
  have hb2 : |Ldist.pmf ℓ * (shannonEntropy Qy - shannonEntropy P)| ≤ C_snd * t ^ 2 := by
    rw [abs_mul, abs_of_pos hpos]
    calc Ldist.pmf ℓ * |shannonEntropy Qy - shannonEntropy P|
        ≤ 1 * (C_snd * t ^ 2) := mul_le_mul hL_le1 hHY_approx (abs_nonneg _) (by positivity)
      _ = C_snd * t ^ 2 := one_mul _
  have hb3 : |Ldist.pmf ℓ * (Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))| ≤ C_cond * t ^ 2 := by
    rw [abs_mul, abs_of_pos hpos]
    calc Ldist.pmf ℓ * |Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)|
        ≤ 1 * (C_cond * t ^ 2) := mul_le_mul hL_le1 hHcond_approx (abs_nonneg _) (by positivity)
      _ = C_cond * t ^ 2 := one_mul _
  have hb4 : |(Ldist.pmf ℓ - 1) * (2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))| ≤
      ((n : ℝ) * a + CL) * (8 * d * i * (n : ℝ) ^ 2) * t ^ 2 := by
    rw [abs_mul]
    have hE2 : |2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)| ≤ 2 * d * i * (n : ℝ) ^ 2 * t * (t * Real.logb 2 (1 / t)) := by
      have h1 : |2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)| =
          2 * d * i * |E_b| * t ^ 2 * Real.logb 2 (1 / t) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hd, abs_of_nonneg hi,
            abs_of_nonneg (sq_nonneg t), abs_of_nonneg hlog_nn]
      rw [h1]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEb_le (by positivity : 0 ≤ 2 * d * i))
        (by positivity : 0 ≤ t ^ 2 * Real.logb 2 (1 / t))
      linarith
    calc |Ldist.pmf ℓ - 1| * |2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)|
        ≤ (((n : ℝ) * a + CL) * t) * (2 * d * i * (n : ℝ) ^ 2 * t * (t * Real.logb 2 (1 / t))) :=
          mul_le_mul hL_sub1 hE2 (abs_nonneg _) (by positivity)
      _ ≤ (((n : ℝ) * a + CL) * t) * (2 * d * i * (n : ℝ) ^ 2 * t * 4) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htlog (by positivity)) (by positivity)
      _ = ((n : ℝ) * a + CL) * (8 * d * i * (n : ℝ) ^ 2) * t ^ 2 := by ring
  calc |(Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) * shannonEntropy P +
          Ldist.pmf ℓ * (shannonEntropy Qy - shannonEntropy P) -
          Ldist.pmf ℓ * (Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)) -
          (Ldist.pmf ℓ - 1) * (2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))|
      ≤ |(Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) * shannonEntropy P +
          Ldist.pmf ℓ * (shannonEntropy Qy - shannonEntropy P) -
          Ldist.pmf ℓ * (Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))| +
        |(Ldist.pmf ℓ - 1) * (2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))| := abs_sub _ _
    _ ≤ |(Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) * shannonEntropy P +
          Ldist.pmf ℓ * (shannonEntropy Qy - shannonEntropy P)| +
        |Ldist.pmf ℓ * (Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))| +
        |(Ldist.pmf ℓ - 1) * (2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))| := by
        linarith [abs_sub ((Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) * shannonEntropy P +
          Ldist.pmf ℓ * (shannonEntropy Qy - shannonEntropy P))
          (Ldist.pmf ℓ * (Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t)))]
    _ ≤ |(Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) * shannonEntropy P| +
        |Ldist.pmf ℓ * (shannonEntropy Qy - shannonEntropy P)| +
        |Ldist.pmf ℓ * (Hcond - 2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))| +
        |(Ldist.pmf ℓ - 1) * (2 * d * i * E_b * t ^ 2 * Real.logb 2 (1 / t))| := by
        linarith [abs_add_le ((Ldist.pmf ℓ - (1 - (n : ℝ) * t * a)) * shannonEntropy P)
          (Ldist.pmf ℓ * (shannonEntropy Qy - shannonEntropy P))]
    _ ≤ C_prod * t ^ 2 := by simp only [C_prod]; linarith

/-! ## Combining layers: Equation (12) on `N_nbhd n` and Theorem 1 -/

lemma idsMI_expansion_N_nbhd (n : ℕ) (hn : 2 ≤ n) (d i : ℝ) (hd : 0 ≤ d) (hi : 0 ≤ i) :
    ∃ (C : ℝ) (t0 : ℝ), 0 ≤ C ∧ 0 < t0 ∧ t0 * (d + i) ≤ 1 / 2 ∧
      ∀ (t : ℝ) (ht : 0 < t) (ht0 : t ≤ t0) (P : ProbDist (Fin n → Bool)), N_nbhd n P →
      |idsMI (t * d) (t * i) n P -
        ((1 - (n : ℝ) * t * (d + i)) * shannonEntropy P +
          (n : ℝ) * t * d * D_n n (by omega) P +
          (n : ℝ) * t * i * R_n n (by omega) P -
          2 * d * i * (∑ x : Fin n → Bool, P.pmf x * b_func n x) * t ^ 2 * Real.logb 2 (1 / t))| ≤
      C * t ^ 2 := by
  obtain ⟨Csub, hCsub_nn, hsub⟩ := layer_sub_one_approx n hn d i hd hi
  obtain ⟨Cadd, hCadd_nn, hadd⟩ := layer_add_one_approx n hn d i hd hi
  obtain ⟨Cfar, hCfar_nn, hfar⟩ := far_layers_approx n hn d i hd hi
  obtain ⟨Cn, t0, hCn_nn, ht0_pos, ht0_half, hn_approx⟩ := layer_n_approx n hn d i hd hi
  refine ⟨Csub + Cadd + Cfar + Cn, t0, by linarith, ht0_pos, ht0_half, fun t ht ht0 P hP => ?_⟩
  have hsum : t * d + t * i ≤ 1 / 2 := by
    have : t * (d + i) ≤ t0 * (d + i) := mul_le_mul_of_nonneg_right ht0 (by linarith)
    linarith
  have hpd : 0 ≤ t * d := by positivity
  have hpi : 0 ≤ t * i := by positivity
  have hp : t * d + t * i ≤ 1 := by linarith
  rw [idsMI_eq_sum_layers (t * d) (t * i) hpd hpi hp n P]
  set f : Fin (2 * n + 1) → ℝ := fun ℓ =>
    if hpos : 0 < (lengthDist (t * d) (t * i) hpd hpi hp n).pmf ℓ then
      (lengthDist (t * d) (t * i) hpd hpi hp n).pmf ℓ *
      mutualInfo (channelJointDist P (layerChannel (t * d) (t * i) hpd hpi hp n ℓ hpos))
    else 0
  set ℓsub : Fin (2 * n + 1) := ⟨n - 1, by omega⟩
  set ℓn : Fin (2 * n + 1) := ⟨n, by omega⟩
  set ℓadd : Fin (2 * n + 1) := ⟨n + 1, by omega⟩
  have hsum_split : ∑ ℓ : Fin (2 * n + 1), f ℓ =
      f ℓsub + f ℓn + f ℓadd +
      ∑ ℓ : Fin (2 * n + 1), if ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1 then f ℓ else 0 := by
    have hpt : ∀ ℓ : Fin (2 * n + 1),
        f ℓ = (if ℓ = ℓsub then f ℓ else 0) + (if ℓ = ℓn then f ℓ else 0) +
              (if ℓ = ℓadd then f ℓ else 0) +
              (if ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1 then f ℓ else 0) := by
      intro ℓ
      by_cases h1 : ℓ.val = n - 1
      · have heq : ℓ = ℓsub := Fin.ext h1
        have hne2 : ℓ ≠ ℓn := fun h => by have := congrArg Fin.val h; dsimp [ℓn] at this; omega
        have hne3 : ℓ ≠ ℓadd := fun h => by have := congrArg Fin.val h; dsimp [ℓadd] at this; omega
        rw [if_pos heq, if_neg hne2, if_neg hne3, if_neg (fun h => h.1 h1)]; ring
      · by_cases h2 : ℓ.val = n
        · have heq : ℓ = ℓn := Fin.ext h2
          have hne1 : ℓ ≠ ℓsub := fun h => h1 (congrArg Fin.val h)
          have hne3 : ℓ ≠ ℓadd := fun h => by have := congrArg Fin.val h; dsimp [ℓadd] at this; omega
          rw [if_neg hne1, if_pos heq, if_neg hne3, if_neg (fun h => h.2.1 h2)]; ring
        · by_cases h3 : ℓ.val = n + 1
          · have heq : ℓ = ℓadd := Fin.ext h3
            have hne1 : ℓ ≠ ℓsub := fun h => h1 (congrArg Fin.val h)
            have hne2 : ℓ ≠ ℓn := fun h => h2 (congrArg Fin.val h)
            rw [if_neg hne1, if_neg hne2, if_pos heq, if_neg (fun h => h.2.2 h3)]; ring
          · have hne1 : ℓ ≠ ℓsub := fun h => h1 (congrArg Fin.val h)
            have hne2 : ℓ ≠ ℓn := fun h => h2 (congrArg Fin.val h)
            have hne3 : ℓ ≠ ℓadd := fun h => h3 (congrArg Fin.val h)
            rw [if_neg hne1, if_neg hne2, if_neg hne3, if_pos ⟨h1, h2, h3⟩]; ring
    rw [Finset.sum_congr rfl (fun ℓ _ => hpt ℓ), Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change |∑ ℓ : Fin (2 * n + 1), f ℓ - _| ≤ _
  rw [hsum_split]
  have h1 := hsub t ht hsum P
  have h2 := hadd t ht hsum P
  have h3 := hfar t ht hsum P
  have h4 := hn_approx t ht ht0 hsum P hP
  set A1 := f ℓsub - (n : ℝ) * t * d * D_n n (by omega) P
  set A2 := f ℓadd - (n : ℝ) * t * i * R_n n (by omega) P
  set A3 := ∑ ℓ : Fin (2 * n + 1), if ℓ.val ≠ n - 1 ∧ ℓ.val ≠ n ∧ ℓ.val ≠ n + 1 then f ℓ else 0
  set A4 := f ℓn - ((1 - (n : ℝ) * t * (d + i)) * shannonEntropy P -
      2 * d * i * (∑ x : Fin n → Bool, P.pmf x * b_func n x) * t ^ 2 * Real.logb 2 (1 / t))
  have hcomb : f ℓsub + f ℓn + f ℓadd + A3 -
      ((1 - (n : ℝ) * t * (d + i)) * shannonEntropy P +
        (n : ℝ) * t * d * D_n n (by omega) P +
        (n : ℝ) * t * i * R_n n (by omega) P -
        2 * d * i * (∑ x : Fin n → Bool, P.pmf x * b_func n x) * t ^ 2 * Real.logb 2 (1 / t)) =
      A1 + A2 + A3 + A4 := by
    simp only [A1, A2, A4]; ring
  rw [hcomb]
  calc |A1 + A2 + A3 + A4|
      ≤ |A1 + A2 + A3| + |A4| := abs_add_le _ _
    _ ≤ |A1 + A2| + |A3| + |A4| := by linarith [abs_add_le (A1 + A2) A3]
    _ ≤ |A1| + |A2| + |A3| + |A4| := by linarith [abs_add_le A1 A2]
    _ ≤ Csub * t ^ 2 + Cadd * t ^ 2 + Cfar * t ^ 2 + Cn * t ^ 2 := by linarith
    _ = (Csub + Cadd + Cfar + Cn) * t ^ 2 := by ring

private lemma shannonEntropy_uniform_bits (n : ℕ) :
    shannonEntropy (ProbDist.uniform : ProbDist (Fin n → Bool)) = (n : ℝ) := by
  unfold shannonEntropy
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hpmf : ∀ x : Fin n → Bool,
      negPLogP ((ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x) = (n : ℝ) / (2 : ℝ) ^ n := by
    intro x
    unfold negPLogP
    simp only [ProbDist.uniform, hcard]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
    rw [if_neg (not_le.mpr hpos), one_div, log2_eq_logb, Real.logb_inv, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
    ring
  simp_rw [hpmf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- Uniform-input expansion of Theorem 1 (eq. (9) at `P = U_n`). -/
theorem thm1_uniform_expansion (n : ℕ) (hn : 2 ≤ n) (d i : ℝ) (hd : 0 ≤ d) (hi : 0 ≤ i) :
    ∃ (C : ℝ) (t0 : ℝ), 0 ≤ C ∧ 0 < t0 ∧ t0 * (d + i) ≤ 1 / 2 ∧
      ∀ (t : ℝ) (ht : 0 < t) (ht0 : t ≤ t0),
      |idsMI (t * d) (t * i) n (ProbDist.uniform : ProbDist (Fin n → Bool)) -
        ((n : ℝ) - t * (n : ℝ) * (d + i) * (1 + Real.logb 2 (n : ℝ) - c_n n) -
          2 * d * i * B_n n * t ^ 2 * Real.logb 2 (1 / t))| ≤ C * t ^ 2 := by
  obtain ⟨C, t0, hC_nn, ht0_pos, ht0_half, hexp⟩ := idsMI_expansion_N_nbhd n hn d i hd hi
  refine ⟨C, t0, hC_nn, ht0_pos, ht0_half, fun t ht ht0 => ?_⟩
  have h := hexp t ht ht0 (ProbDist.uniform : ProbDist (Fin n → Bool)) (uniform_mem_N_nbhd n)
  have hHU := shannonEntropy_uniform_bits n
  have hD := D_n_uniform n (by omega)
  have hR := R_n_uniform n (by omega)
  have hB := expected_b_func_uniform n (by omega)
  have hU_pmf : ∀ x : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x = (1 / 2 : ℝ) ^ n := by
    intro x
    simp only [ProbDist.uniform, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
  have hEb : ∑ x : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x * b_func n x = B_n n := by
    simp_rw [hU_pmf]; exact hB
  rw [hHU, hD, hR, hEb] at h
  have hsimp : (1 - (n : ℝ) * t * (d + i)) * (n : ℝ) +
      (n : ℝ) * t * d * ((n : ℝ) - 1 - Real.logb 2 (n : ℝ) + c_n n) +
      (n : ℝ) * t * i * ((n : ℝ) - 1 - Real.logb 2 (n : ℝ) + c_n n) -
      2 * d * i * B_n n * t ^ 2 * Real.logb 2 (1 / t) =
      (n : ℝ) - t * (n : ℝ) * (d + i) * (1 + Real.logb 2 (n : ℝ) - c_n n) -
        2 * d * i * B_n n * t ^ 2 * Real.logb 2 (1 / t) := by ring
  rwa [hsimp] at h

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (Universal Finite-Blocklength Expansion of `J_n`, eq. (9)).**
For every `n ≥ 2` and direction `(d, i) ∈ ℝ_{≥ 0}^2`, as `t ↓ 0`,
`idsMaxMI (t * d) (t * i) n = n - t n (d + i) (1 + log2 n - c_n) - 2 d i B_n t^2 log2(1/t) + O(t^2)`. -/
theorem thm1_maxMI_expansion (n : ℕ) (hn : 2 ≤ n) (d i : ℝ) (hd : 0 ≤ d) (hi : 0 ≤ i) :
    ∃ (C : ℝ) (t0 : ℝ), 0 ≤ C ∧ 0 < t0 ∧ t0 * (d + i) ≤ 1 / 2 ∧
      ∀ (t : ℝ) (ht : 0 < t) (ht0 : t ≤ t0),
      |idsMaxMI (t * d) (t * i) n -
        ((n : ℝ) - t * (n : ℝ) * (d + i) * (1 + Real.logb 2 (n : ℝ) - c_n n) -
          2 * d * i * B_n n * t ^ 2 * Real.logb 2 (1 / t))| ≤ C * t ^ 2 := by
  obtain ⟨Cexp, t0_exp, hCexp_nn, ht0_exp_pos, ht0_exp_half, hexp⟩ := idsMI_expansion_N_nbhd n hn d i hd hi
  obtain ⟨CU, t0_U, hCU_nn, ht0_U_pos, ht0_U_half, hU_exp⟩ := thm1_uniform_expansion n hn d i hd hi
  obtain ⟨LD, hLD_nn, hLD⟩ := D_n_lipschitz_N_nbhd n (by omega)
  obtain ⟨LR, hLR_nn, hLR⟩ := R_n_lipschitz_N_nbhd n (by omega)
  set a : ℝ := d + i
  set U := (ProbDist.uniform : ProbDist (Fin n → Bool))
  -- Upper bound on `n - I_U` for `t ≤ min 1 t0_U`: `n - I_U ≤ K_U * t`
  set K_U : ℝ := (n : ℝ) * a * |1 + Real.logb 2 (n : ℝ) - c_n n| +
      8 * d * i * B_n n + CU
  have hKU_nn : 0 ≤ K_U := by
    have hBn_pos := B_n_pos n hn
    have ha_nn : 0 ≤ a := by linarith
    positivity
  -- Choose `t1 > 0` so that `t1 ≤ min 1 (min t0_exp t0_U)`, `t1 * n * a ≤ 1/2`,
  -- and `2 * Real.log 2 * K_U * t1 ≤ (1/2)^(2*(n+1))` (so any `P` with `I_P ≥ I_U` lies in `N_nbhd n`).
  set t_pin : ℝ := (1 / 2 : ℝ) ^ (2 * (n + 1)) / (2 * Real.log 2 * (K_U + 1))
  set t_lin : ℝ := 1 / (2 * (n : ℝ) * (a + 1))
  set t1 : ℝ := min (min 1 (min t0_exp t0_U)) (min t_pin t_lin)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht1_pos : 0 < t1 := by
    have ha_nn : 0 ≤ a := by linarith
    have h1 : 0 < t_pin := by positivity
    have h2 : 0 < t_lin := by positivity
    exact lt_min (lt_min one_pos (lt_min ht0_exp_pos ht0_U_pos)) (lt_min h1 h2)
  have ht1_le1 : t1 ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht1_exp : t1 ≤ t0_exp := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht1_U : t1 ≤ t0_U := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have ht1_pin : t1 ≤ t_pin := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht1_lin : t1 ≤ t_lin := le_trans (min_le_right _ _) (min_le_right _ _)
  have ht1_half : t1 * a ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right ht1_exp (by linarith)) ht0_exp_half
  set K_1 : ℝ := (n : ℝ) * d * LD + (n : ℝ) * i * LR + 8 * d * i * (n : ℝ) ^ 2
  set C_gap : ℝ := K_1 ^ 2 * Real.log 2 + 2 * Cexp
  refine ⟨CU + C_gap, t1, by positivity, ht1_pos, ht1_half, fun t ht ht1 => ?_⟩
  have ht_le1 : t ≤ 1 := le_trans ht1 ht1_le1
  have ht_exp : t ≤ t0_exp := le_trans ht1 ht1_exp
  have ht_U : t ≤ t0_U := le_trans ht1 ht1_U
  have hpd : 0 ≤ t * d := by positivity
  have hpi : 0 ≤ t * i := by positivity
  have hp : t * d + t * i ≤ 1 := by
    have : t * a ≤ t1 * a := mul_le_mul_of_nonneg_right ht1 (by linarith)
    simp only [a] at this; linarith
  -- Lower bound: `idsMI U ≤ idsMaxMI`
  have hge : idsMI (t * d) (t * i) n U ≤ idsMaxMI (t * d) (t * i) n := by
    unfold idsMaxMI
    exact le_csSup (idsMaxMI_bddAbove hpd hpi hp n) ⟨U, rfl⟩
  -- Upper bound: `idsMaxMI ≤ idsMI U + C_gap * t^2`
  have hle : idsMaxMI (t * d) (t * i) n ≤ idsMI (t * d) (t * i) n U + C_gap * t ^ 2 := by
    unfold idsMaxMI
    refine csSup_le ⟨idsMI (t * d) (t * i) n U, U, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    by_cases hbetter : idsMI (t * d) (t * i) n P ≤ idsMI (t * d) (t * i) n U
    · linarith [show 0 ≤ C_gap * t ^ 2 by positivity]
    · push Not at hbetter
      -- Step 1: `n - H(P) ≤ K_U * t`, hence `z := ‖P - U‖_1 ≤ (1/2)^(n+1)`, so `P ∈ N_nbhd n`!
      have hMI_le_H : idsMI (t * d) (t * i) n P ≤ shannonEntropy P := by
        rw [idsMI_eq_mutualInfo (t * d) (t * i) hpd hpi hp n P]
        have hcond := condEntropy_nonneg (idsXYDist (t * d) (t * i) hpd hpi hp n P)
        unfold mutualInfo
        unfold condEntropy at hcond
        rw [idsXYDist_fst]
        linarith
      have hU_lb : (n : ℝ) - K_U * t ≤ idsMI (t * d) (t * i) n U := by
        have hUe := hU_exp t ht ht_U
        have h1 := (abs_le.mp hUe).1
        have htlog : t * Real.logb 2 (1 / t) ≤ 4 := mul_logb_inv_le_four ht ht_le1
        have hBn_nn : 0 ≤ B_n n := le_of_lt (B_n_pos n hn)
        have hterm1 : t * (n : ℝ) * a * (1 + Real.logb 2 (n : ℝ) - c_n n) ≤
            (n : ℝ) * a * |1 + Real.logb 2 (n : ℝ) - c_n n| * t := by
          have := le_abs_self (1 + Real.logb 2 (n : ℝ) - c_n n)
          have ha_nn : 0 ≤ a := by linarith
          have hnn : 0 ≤ t * (n : ℝ) * a := by positivity
          nlinarith
        have hterm2 : 2 * d * i * B_n n * t ^ 2 * Real.logb 2 (1 / t) ≤ 8 * d * i * B_n n * t := by
          calc 2 * d * i * B_n n * t ^ 2 * Real.logb 2 (1 / t)
              = 2 * d * i * B_n n * t * (t * Real.logb 2 (1 / t)) := by ring
            _ ≤ 2 * d * i * B_n n * t * 4 := mul_le_mul_of_nonneg_left htlog (by positivity)
            _ = 8 * d * i * B_n n * t := by ring
        have hterm3 : CU * t ^ 2 ≤ CU * t := mul_le_mul_of_nonneg_left (by nlinarith) hCU_nn
        simp only [K_U]; linarith
      set z : ℝ := ∑ x : Fin n → Bool, |P.pmf x - (1 / 2 : ℝ) ^ n|
      have hz_nn : 0 ≤ z := Finset.sum_nonneg (fun x _ => abs_nonneg _)
      have hpin : shannonEntropy P ≤ (n : ℝ) - z ^ 2 / (2 * Real.log 2) := by
        have h1 := shannonEntropy_le_sub_l1_sq n P
        have hU_pmf' : ∀ x : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x = (1 / 2 : ℝ) ^ n := by
          intro x
          simp only [ProbDist.uniform, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
        simp_rw [hU_pmf'] at h1
        simpa [z, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
      have hz_sq : z ^ 2 ≤ 2 * Real.log 2 * K_U * t := by
        have h1 : z ^ 2 / (2 * Real.log 2) ≤ K_U * t := by linarith
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      have hP_nbhd : N_nbhd n P := by
        intro x
        have hz_le : z ≤ (1 / 2 : ℝ) ^ (n + 1) := by
          have hz2_le : z ^ 2 ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 := by
            have hpow : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = (1 / 2 : ℝ) ^ (2 * (n + 1)) := by
              rw [← pow_mul, mul_comm]
            rw [hpow]
            calc z ^ 2 ≤ 2 * Real.log 2 * K_U * t := hz_sq
              _ ≤ 2 * Real.log 2 * (K_U + 1) * t := by nlinarith
              _ ≤ 2 * Real.log 2 * (K_U + 1) * t_pin :=
                  mul_le_mul_of_nonneg_left (le_trans ht1 ht1_pin) (by positivity)
              _ = (1 / 2 : ℝ) ^ (2 * (n + 1)) := by simp only [t_pin]; field_simp
          by_contra hgt; push Not at hgt
          have hc_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
          have : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 < z ^ 2 := sq_lt_sq' (by linarith) hgt
          linarith
        have hx_le : |P.pmf x - (1 / 2 : ℝ) ^ n| ≤ z :=
          Finset.single_le_sum (f := fun y : Fin n → Bool => |P.pmf y - (1 / 2 : ℝ) ^ n|)
            (fun y _ => abs_nonneg _) (Finset.mem_univ x)
        have hpow_half : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
        have := (abs_le.mp (le_trans hx_le hz_le)).1
        linarith
      -- Step 2: Apply `hexp` to both `P` and `U` on `N_nbhd n`!
      have hP_exp := hexp t ht ht_exp P hP_nbhd
      have hU_exp' := hexp t ht ht_exp U (uniform_mem_N_nbhd n)
      have hHU := shannonEntropy_uniform_bits n
      have hU_pmf : ∀ x : Fin n → Bool, U.pmf x = (1 / 2 : ℝ) ^ n := by
        intro x
        simp only [U, ProbDist.uniform, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
      have hPU_l1 : ∑ x : Fin n → Bool, |P.pmf x - U.pmf x| = z := by
        simp_rw [hU_pmf]; rfl
      have hD_diff : |D_n n (by omega) P - D_n n (by omega) U| ≤ LD * z := by
        rw [← hPU_l1]; exact hLD P U hP_nbhd (uniform_mem_N_nbhd n)
      have hR_diff : |R_n n (by omega) P - R_n n (by omega) U| ≤ LR * z := by
        rw [← hPU_l1]; exact hLR P U hP_nbhd (uniform_mem_N_nbhd n)
      have hb_diff : |∑ x : Fin n → Bool, P.pmf x * b_func n x -
          ∑ x : Fin n → Bool, U.pmf x * b_func n x| ≤ (n : ℝ) ^ 2 * z := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ x : Fin n → Bool, (P.pmf x * b_func n x - U.pmf x * b_func n x)|
            ≤ ∑ x : Fin n → Bool, |P.pmf x * b_func n x - U.pmf x * b_func n x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Fin n → Bool, |P.pmf x - U.pmf x| * (n : ℝ) ^ 2 := by
              refine Finset.sum_le_sum (fun x _ => ?_)
              have hfac : P.pmf x * b_func n x - U.pmf x * b_func n x = (P.pmf x - U.pmf x) * b_func n x := by ring
              rw [hfac, abs_mul]
              have hb_nn : 0 ≤ b_func n x := Finset.sum_nonneg (fun y _ => by
                split_ifs; exact A_coeff_nonneg n x y; exact le_rfl)
              have hb_le : b_func n x ≤ (n : ℝ) ^ 2 := by
                unfold b_func
                calc ∑ y : Fin n → Bool, (if y ≠ x then A_coeff n x y else 0)
                    ≤ ∑ y : Fin n → Bool, A_coeff n x y :=
                      Finset.sum_le_sum (fun y _ => by split_ifs; exact le_rfl; exact A_coeff_nonneg n x y)
                  _ = (n : ℝ) * ((n : ℝ) - 1) := sum_A_coeff n x
                  _ ≤ (n : ℝ) ^ 2 := by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
              rw [abs_of_nonneg hb_nn]
              exact mul_le_mul_of_nonneg_left hb_le (abs_nonneg _)
          _ = (n : ℝ) ^ 2 * z := by rw [← Finset.sum_mul, hPU_l1]; ring
      have hnta_le : (n : ℝ) * t * a ≤ 1 / 2 := by
        have ht_lin' : t ≤ 1 / (2 * (n : ℝ) * (a + 1)) := le_trans ht1 ht1_lin
        have ha_nn : 0 ≤ a := by linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        calc (n : ℝ) * t * a ≤ (n : ℝ) * (1 / (2 * (n : ℝ) * (a + 1))) * a :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_lin' (le_of_lt hn_pos)) ha_nn
          _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ) * (a + 1))) * (a + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 1 / 2 := by
              have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
              have ha1 : a + 1 ≠ 0 := by linarith
              field_simp [hn_ne, ha1]
      have hH_term : (1 - (n : ℝ) * t * a) * (shannonEntropy P - (n : ℝ)) ≤ -(z ^ 2 / (4 * Real.log 2)) := by
        have h1 : shannonEntropy P - (n : ℝ) ≤ -(z ^ 2 / (2 * Real.log 2)) := by linarith only [hpin]
        have h2 : 1 / 2 ≤ 1 - (n : ℝ) * t * a := by linarith only [hnta_le]
        have h3 : 0 ≤ z ^ 2 / (2 * Real.log 2) := by positivity
        calc (1 - (n : ℝ) * t * a) * (shannonEntropy P - (n : ℝ))
            ≤ (1 - (n : ℝ) * t * a) * (-(z ^ 2 / (2 * Real.log 2))) :=
              mul_le_mul_of_nonneg_left h1 (by linarith only [h2])
          _ ≤ (1 / 2 : ℝ) * (-(z ^ 2 / (2 * Real.log 2))) := by nlinarith only [h2, h3]
          _ = -(z ^ 2 / (4 * Real.log 2)) := by ring
      have hlog_nn : 0 ≤ Real.logb 2 (1 / t) := by
        apply Real.logb_nonneg (by norm_num); rw [one_le_div ht]; exact ht_le1
      have htlog : t * Real.logb 2 (1 / t) ≤ 4 := mul_logb_inv_le_four ht ht_le1
      have hEb_term : -(2 * d * i * (∑ x : Fin n → Bool, P.pmf x * b_func n x -
          ∑ x : Fin n → Bool, U.pmf x * b_func n x) * t ^ 2 * Real.logb 2 (1 / t)) ≤
          8 * d * i * (n : ℝ) ^ 2 * t * z := by
        have h1 : -(∑ x : Fin n → Bool, P.pmf x * b_func n x -
            ∑ x : Fin n → Bool, U.pmf x * b_func n x) ≤ (n : ℝ) ^ 2 * z := by
          linarith [(abs_le.mp hb_diff).1]
        have h2 : 0 ≤ 2 * d * i * t ^ 2 * Real.logb 2 (1 / t) := by positivity
        calc -(2 * d * i * (∑ x : Fin n → Bool, P.pmf x * b_func n x -
                ∑ x : Fin n → Bool, U.pmf x * b_func n x) * t ^ 2 * Real.logb 2 (1 / t))
            = (-(∑ x : Fin n → Bool, P.pmf x * b_func n x -
                ∑ x : Fin n → Bool, U.pmf x * b_func n x)) * (2 * d * i * t ^ 2 * Real.logb 2 (1 / t)) := by ring
          _ ≤ ((n : ℝ) ^ 2 * z) * (2 * d * i * t ^ 2 * Real.logb 2 (1 / t)) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ = 2 * d * i * (n : ℝ) ^ 2 * t * z * (t * Real.logb 2 (1 / t)) := by ring
          _ ≤ 2 * d * i * (n : ℝ) ^ 2 * t * z * 4 := mul_le_mul_of_nonneg_left htlog (by positivity)
          _ = 8 * d * i * (n : ℝ) ^ 2 * t * z := by ring
      have hquad : -(z ^ 2 / (4 * Real.log 2)) + K_1 * t * z ≤ K_1 ^ 2 * Real.log 2 * t ^ 2 := by
        have hsq : 0 ≤ (z - 2 * Real.log 2 * K_1 * t) ^ 2 := sq_nonneg _
        have h4 : 0 < 4 * Real.log 2 := by positivity
        have hdiv : 0 ≤ (z - 2 * Real.log 2 * K_1 * t) ^ 2 / (4 * Real.log 2) := div_nonneg hsq (le_of_lt h4)
        have hexp_sq : (z - 2 * Real.log 2 * K_1 * t) ^ 2 / (4 * Real.log 2) =
            z ^ 2 / (4 * Real.log 2) - K_1 * t * z + K_1 ^ 2 * Real.log 2 * t ^ 2 := by
          field_simp; ring
        linarith
      have hP_ub := (abs_le.mp hP_exp).2
      have hU_lb' := (abs_le.mp hU_exp').1
      rw [hHU] at hU_lb'
      have hD_ub : (n : ℝ) * t * d * (D_n n (by omega) P - D_n n (by omega) U) ≤
          (n : ℝ) * d * LD * t * z := by
        have hD1 := (abs_le.mp hD_diff).2
        have hnn : 0 ≤ (n : ℝ) * t * d := by positivity
        calc (n : ℝ) * t * d * (D_n n (by omega) P - D_n n (by omega) U)
            ≤ (n : ℝ) * t * d * (LD * z) := mul_le_mul_of_nonneg_left hD1 hnn
          _ = (n : ℝ) * d * LD * t * z := by ring
      have hR_ub : (n : ℝ) * t * i * (R_n n (by omega) P - R_n n (by omega) U) ≤
          (n : ℝ) * i * LR * t * z := by
        have hR1 := (abs_le.mp hR_diff).2
        have hnn : 0 ≤ (n : ℝ) * t * i := by positivity
        calc (n : ℝ) * t * i * (R_n n (by omega) P - R_n n (by omega) U)
            ≤ (n : ℝ) * t * i * (LR * z) := mul_le_mul_of_nonneg_left hR1 hnn
          _ = (n : ℝ) * i * LR * t * z := by ring
      have hcomb_diff : idsMI (t * d) (t * i) n P - idsMI (t * d) (t * i) n U ≤
          (1 - (n : ℝ) * t * a) * (shannonEntropy P - (n : ℝ)) +
          (n : ℝ) * t * d * (D_n n (by omega) P - D_n n (by omega) U) +
          (n : ℝ) * t * i * (R_n n (by omega) P - R_n n (by omega) U) -
          2 * d * i * (∑ x : Fin n → Bool, P.pmf x * b_func n x -
            ∑ x : Fin n → Bool, U.pmf x * b_func n x) * t ^ 2 * Real.logb 2 (1 / t) +
          2 * Cexp * t ^ 2 := by
        linarith only [hP_ub, hU_lb']
      have hK1_eq : (n : ℝ) * d * LD * t * z + (n : ℝ) * i * LR * t * z + 8 * d * i * (n : ℝ) ^ 2 * t * z =
          K_1 * t * z := by simp only [K_1]; ring
      have hCgap_eq : K_1 ^ 2 * Real.log 2 * t ^ 2 + 2 * Cexp * t ^ 2 = C_gap * t ^ 2 := by
        simp only [C_gap]; ring
      linarith only [hcomb_diff, hH_term, hD_ub, hR_ub, hEb_term, hK1_eq, hquad, hCgap_eq]
  -- Combine `hge`, `hle`, and `hU_exp`!
  have hUe := hU_exp t ht ht_U
  rw [abs_le] at hUe ⊢
  constructor <;> linarith only [hge, hle, hUe.1, hUe.2]

/-- **Theorem 1 (Jensen gap expansion, eq. (11)).** -/
theorem thm1_jensen_gap (n : ℕ) (hn : 2 ≤ n) (d i d' i' lam : ℝ)
    (hd : 0 ≤ d) (hi : 0 ≤ i) (hd' : 0 ≤ d') (hi' : 0 ≤ i')
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ (C : ℝ) (t0 : ℝ), 0 ≤ C ∧ 0 < t0 ∧
      t0 * (d + i) ≤ 1 / 2 ∧ t0 * (d' + i') ≤ 1 / 2 ∧
      ∀ (t : ℝ) (ht : 0 < t) (ht0 : t ≤ t0),
      |(lam * idsMaxMI (t * d) (t * i) n + (1 - lam) * idsMaxMI (t * d') (t * i') n -
        idsMaxMI (t * (lam * d + (1 - lam) * d')) (t * (lam * i + (1 - lam) * i')) n) -
       (-2 * B_n n * lam * (1 - lam) * (d - d') * (i - i') * t ^ 2 * Real.logb 2 (1 / t))| ≤
      C * t ^ 2 := by
  set dbar := lam * d + (1 - lam) * d'
  set ibar := lam * i + (1 - lam) * i'
  have hdbar : 0 ≤ dbar := by nlinarith
  have hibar : 0 ≤ ibar := by nlinarith
  obtain ⟨C1, t1, hC1, ht1_pos, ht1_half, h1⟩ := thm1_maxMI_expansion n hn d i hd hi
  obtain ⟨C2, t2, hC2, ht2_pos, ht2_half, h2⟩ := thm1_maxMI_expansion n hn d' i' hd' hi'
  obtain ⟨C3, t3, hC3, ht3_pos, ht3_half, h3⟩ := thm1_maxMI_expansion n hn dbar ibar hdbar hibar
  set t0 := min t1 (min t2 t3)
  have ht0_pos : 0 < t0 := lt_min ht1_pos (lt_min ht2_pos ht3_pos)
  have ht0_1 : t0 ≤ t1 := min_le_left _ _
  have ht0_2 : t0 ≤ t2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht0_3 : t0 ≤ t3 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨lam * C1 + (1 - lam) * C2 + C3, t0, by nlinarith, ht0_pos,
    le_trans (mul_le_mul_of_nonneg_right ht0_1 (by linarith)) ht1_half,
    le_trans (mul_le_mul_of_nonneg_right ht0_2 (by linarith)) ht2_half,
    fun t ht ht0 => ?_⟩
  have he1 := h1 t ht (le_trans ht0 ht0_1)
  have he2 := h2 t ht (le_trans ht0 ht0_2)
  have he3 := h3 t ht (le_trans ht0 ht0_3)
  -- Key algebraic identity: `lam * d * i + (1 - lam) * d' * i' - dbar * ibar = lam * (1 - lam) * (d - d') * (i - i')`
  have hid : lam * (d * i) + (1 - lam) * (d' * i') - dbar * ibar =
      lam * (1 - lam) * (d - d') * (i - i') := by simp only [dbar, ibar]; ring
  set e1 := idsMaxMI (t * d) (t * i) n -
      ((n : ℝ) - t * (n : ℝ) * (d + i) * (1 + Real.logb 2 (n : ℝ) - c_n n) -
        2 * d * i * B_n n * t ^ 2 * Real.logb 2 (1 / t))
  set e2 := idsMaxMI (t * d') (t * i') n -
      ((n : ℝ) - t * (n : ℝ) * (d' + i') * (1 + Real.logb 2 (n : ℝ) - c_n n) -
        2 * d' * i' * B_n n * t ^ 2 * Real.logb 2 (1 / t))
  set e3 := idsMaxMI (t * dbar) (t * ibar) n -
      ((n : ℝ) - t * (n : ℝ) * (dbar + ibar) * (1 + Real.logb 2 (n : ℝ) - c_n n) -
        2 * dbar * ibar * B_n n * t ^ 2 * Real.logb 2 (1 / t))
  have hcomb : (lam * idsMaxMI (t * d) (t * i) n + (1 - lam) * idsMaxMI (t * d') (t * i') n -
        idsMaxMI (t * dbar) (t * ibar) n) -
       (-2 * B_n n * lam * (1 - lam) * (d - d') * (i - i') * t ^ 2 * Real.logb 2 (1 / t)) =
      lam * e1 + (1 - lam) * e2 - e3 := by
    simp only [e1, e2, e3, dbar, ibar]; ring
  rw [hcomb]
  calc |lam * e1 + (1 - lam) * e2 - e3|
      ≤ |lam * e1 + (1 - lam) * e2| + |e3| := abs_sub _ _
    _ ≤ |lam * e1| + |(1 - lam) * e2| + |e3| := by linarith [abs_add_le (lam * e1) ((1 - lam) * e2)]
    _ = lam * |e1| + (1 - lam) * |e2| + |e3| := by
        rw [abs_mul, abs_mul, abs_of_pos hlam0, abs_of_pos (sub_pos.mpr hlam1)]
    _ ≤ lam * (C1 * t ^ 2) + (1 - lam) * (C2 * t ^ 2) + C3 * t ^ 2 := by nlinarith
    _ = (lam * C1 + (1 - lam) * C2 + C3) * t ^ 2 := by ring

/-- **Theorem 1(1): Universal strict Jensen violation whenever `(d - d')(i - i') > 0`.** -/
theorem thm1_strict_violation (n : ℕ) (hn : 2 ≤ n) (d i d' i' lam : ℝ)
    (hd : 0 ≤ d) (hi : 0 ≤ i) (hd' : 0 ≤ d') (hi' : 0 ≤ i')
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hpos_prod : 0 < (d - d') * (i - i')) :
    ∃ t0 : ℝ, 0 < t0 ∧ t0 * (d + i) ≤ 1 / 2 ∧ t0 * (d' + i') ≤ 1 / 2 ∧
      ∀ (t : ℝ), 0 < t → t ≤ t0 →
        lam * idsMaxMI (t * d) (t * i) n + (1 - lam) * idsMaxMI (t * d') (t * i') n <
        idsMaxMI (t * (lam * d + (1 - lam) * d')) (t * (lam * i + (1 - lam) * i')) n := by
  obtain ⟨C, t1, hC_nn, ht1_pos, ht1_d, ht1_d', hgap⟩ :=
    thm1_jensen_gap n hn d i d' i' lam hd hi hd' hi' hlam0 hlam1
  set K : ℝ := 2 * B_n n * lam * (1 - lam) * ((d - d') * (i - i'))
  have hK_pos : 0 < K := by
    have hBn := B_n_pos n hn
    have h1 : 0 < 1 - lam := by linarith
    positivity
  -- Choose `t0 ≤ min t1 (2 ^ (-(C / K + 1)))` so `Real.logb 2 (1 / t) ≥ C / K + 1 > C / K`
  set t2 : ℝ := (2 : ℝ) ^ (-(C / K + 1))
  have ht2_pos : 0 < t2 := Real.rpow_pos_of_pos (by norm_num) _
  set t0 : ℝ := min t1 t2
  have ht0_pos : 0 < t0 := lt_min ht1_pos ht2_pos
  refine ⟨t0, ht0_pos,
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)) ht1_d,
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)) ht1_d',
    fun t ht ht0 => ?_⟩
  have hg := (abs_le.mp (hgap t ht (le_trans ht0 (min_le_left _ _)))).2
  have hlog : C / K + 1 ≤ Real.logb 2 (1 / t) := by
    have ht_le2 : t ≤ t2 := le_trans ht0 (min_le_right _ _)
    have hinv : (2 : ℝ) ^ (C / K + 1) ≤ 1 / t := by
      rw [le_div_iff₀ ht]
      have hmul : (2 : ℝ) ^ (C / K + 1) * t2 = 1 := by
        simp only [t2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (C / K + 1)]
    have hlog_eq : Real.logb 2 ((2 : ℝ) ^ (C / K + 1)) = C / K + 1 := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    rw [← hlog_eq]
    exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hinv
  have hKlog : C < K * Real.logb 2 (1 / t) := by
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hK_pos)
    have hsimp : K * (C / K + 1) = C + K := by field_simp
    linarith
  have hKmul : C * t ^ 2 < K * t ^ 2 * Real.logb 2 (1 / t) := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have := mul_lt_mul_of_pos_right hKlog ht2
    linarith
  have hKeq : -2 * B_n n * lam * (1 - lam) * (d - d') * (i - i') * t ^ 2 * Real.logb 2 (1 / t) =
      -(K * t ^ 2 * Real.logb 2 (1 / t)) := by simp only [K]; ring
  linarith

/-- **Theorem 1(2): Strict Jensen satisfaction whenever `(d - d')(i - i') < 0`.** -/
theorem thm1_strict_satisfaction (n : ℕ) (hn : 2 ≤ n) (d i d' i' lam : ℝ)
    (hd : 0 ≤ d) (hi : 0 ≤ i) (hd' : 0 ≤ d') (hi' : 0 ≤ i')
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hneg_prod : (d - d') * (i - i') < 0) :
    ∃ t0 : ℝ, 0 < t0 ∧ t0 * (d + i) ≤ 1 / 2 ∧ t0 * (d' + i') ≤ 1 / 2 ∧
      ∀ (t : ℝ), 0 < t → t ≤ t0 →
        idsMaxMI (t * (lam * d + (1 - lam) * d')) (t * (lam * i + (1 - lam) * i')) n <
        lam * idsMaxMI (t * d) (t * i) n + (1 - lam) * idsMaxMI (t * d') (t * i') n := by
  obtain ⟨C, t1, hC_nn, ht1_pos, ht1_d, ht1_d', hgap⟩ :=
    thm1_jensen_gap n hn d i d' i' lam hd hi hd' hi' hlam0 hlam1
  set K : ℝ := 2 * B_n n * lam * (1 - lam) * (-((d - d') * (i - i')))
  have hK_pos : 0 < K := by
    have hBn := B_n_pos n hn
    have h1 : 0 < 1 - lam := by linarith
    have h2 : 0 < -((d - d') * (i - i')) := by linarith
    positivity
  set t2 : ℝ := (2 : ℝ) ^ (-(C / K + 1))
  have ht2_pos : 0 < t2 := Real.rpow_pos_of_pos (by norm_num) _
  set t0 : ℝ := min t1 t2
  have ht0_pos : 0 < t0 := lt_min ht1_pos ht2_pos
  refine ⟨t0, ht0_pos,
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)) ht1_d,
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)) ht1_d',
    fun t ht ht0 => ?_⟩
  have hg := (abs_le.mp (hgap t ht (le_trans ht0 (min_le_left _ _)))).1
  have hlog : C / K + 1 ≤ Real.logb 2 (1 / t) := by
    have ht_le2 : t ≤ t2 := le_trans ht0 (min_le_right _ _)
    have hinv : (2 : ℝ) ^ (C / K + 1) ≤ 1 / t := by
      rw [le_div_iff₀ ht]
      have hmul : (2 : ℝ) ^ (C / K + 1) * t2 = 1 := by
        simp only [t2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (C / K + 1)]
    have hlog_eq : Real.logb 2 ((2 : ℝ) ^ (C / K + 1)) = C / K + 1 := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    rw [← hlog_eq]
    exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hinv
  have hKlog : C < K * Real.logb 2 (1 / t) := by
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hK_pos)
    have hsimp : K * (C / K + 1) = C + K := by field_simp
    linarith
  have hKmul : C * t ^ 2 < K * t ^ 2 * Real.logb 2 (1 / t) := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have := mul_lt_mul_of_pos_right hKlog ht2
    linarith
  have hKeq : -2 * B_n n * lam * (1 - lam) * (d - d') * (i - i') * t ^ 2 * Real.logb 2 (1 / t) =
      K * t ^ 2 * Real.logb 2 (1 / t) := by simp only [K]; ring
  linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
