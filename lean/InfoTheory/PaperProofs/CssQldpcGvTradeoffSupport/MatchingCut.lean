import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# Random-matching cut expansion (`lem:matching-cut`)

For `0 ≤ τX < αX < 1`, `0 ≤ τZ < αZ < 1`, `γ > 0`, `θmin = min(αX - τX, αZ - τZ)`,
integer `Δ > (6 ln 2) / (γ θmin²)`, and every `n ≥ 1`, there exist `Δ` permutations
`π : Fin Δ → Equiv.Perm (Fin n)` forming a `Δ`-regular bipartite multigraph on `Fin n ⊔ Fin n`
such that for both sectors `s ∈ {X, Z}` and all `U, T : Finset (Fin n)`:
`|U| ≥ γ n ∧ |T| ≤ τ_s n → e(U, T) < α_s Δ |U|`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.MatchingCut

/-- Number of edges (with multiplicity) from `U` to `T` in a union of `Δ` matchings. -/
def matchingCutCount {n Δ : ℕ} (π : Fin Δ → Equiv.Perm (Fin n))
    (U T : Finset (Fin n)) : ℕ :=
  ∑ i : Fin Δ, (U.filter fun u => π i u ∈ T).card

/-- Elementary logarithm bounds for `y ≥ 0`: `y - y^2 / 2 ≤ log(1 + y) ≤ y`. -/
theorem log_one_add_le_self {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ y := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y)
  linarith

theorem sub_sq_div_two_le_log_one_add {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have h1 := (Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_id t).const_add 1)
    have h2 := (hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const 2))
    convert h1.sub h2 using 1
    · ext s; simp [f]
    · field_simp [ht1.ne']; ring
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have ht0 : 0 ≤ t := interior_subset ht
      exact div_nonneg (sq_nonneg t) (by linarith)
  have hge : f 0 ≤ f y := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hy) hy
  rw [hf0] at hge
  dsimp [f] at hge
  linarith

/-- Exact falling-factorial count of permutations sending a subset `S` into `T`. -/
theorem card_perm_mapsTo : ∀ {n : ℕ} (S T : Finset (Fin n)),
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ u ∈ S, π u ∈ T).card =
      (n - S.card).factorial * Nat.descFactorial T.card S.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro S T
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [Fintype.card_perm]
  | succ m ih =>
    intro S T
    by_cases hS : S = ∅
    · subst hS
      simp [Fintype.card_perm]
    · obtain ⟨a, haS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      let S' := S.erase a
      have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem haS
      have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a, haS⟩
      -- Fiber over `b = π a ∈ T`
      have hfib : (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => ∀ u ∈ S, π u ∈ T).card =
          ∑ b ∈ T, (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            π a = b ∧ ∀ u ∈ S', π u ∈ T.erase b).card := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) => ∀ u ∈ S, π u ∈ T)
          (t := T) (f := fun π : Equiv.Perm (Fin (m + 1)) => π a)
          (fun π hπ => (Finset.mem_filter.mp hπ).2 a haS)
        rw [hpart]
        refine Finset.sum_congr rfl fun b hbT => ?_
        congr 1; ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨hall, hpa⟩
          refine ⟨hpa, fun u hu => ?_⟩
          have ⟨hua, huS⟩ := Finset.mem_erase.mp hu
          exact ⟨fun h => hua (π.injective (h.trans hpa.symm)), hall u huS⟩
        · rintro ⟨hpa, hall⟩
          refine ⟨?_, hpa⟩
          intro u hu
          by_cases hua : u = a
          · subst hua; rw [hpa]; exact hbT
          · exact (hall u (Finset.mem_erase.mpr ⟨hua, hu⟩)).2
      rw [hfib]
      have hterm : ∀ b ∈ T,
          (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
            π a = b ∧ ∀ u ∈ S', π u ∈ T.erase b).card =
          (m + 1 - S.card).factorial * Nat.descFactorial (T.card - 1) (S.card - 1) := by
        intro b hbT
        let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap a b
        have hcount_swap :
            (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
              π a = b ∧ ∀ u ∈ S', π u ∈ T.erase b).card =
            (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) =>
              σ a = a ∧ ∀ u ∈ S', σ u ∈ (T.erase b).map τ.toEmbedding).card := by
          refine Finset.card_bij (fun π _ => τ * π) ?_ ?_ ?_
          · intro π hπ
            obtain ⟨hpa, hrest⟩ := (Finset.mem_filter.mp hπ).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · change τ (π a) = a; rw [hpa]; exact Equiv.swap_apply_right a b
            · intro u hu
              exact Finset.mem_map.mpr ⟨π u, hrest u hu, rfl⟩
          · intro π1 _ π2 _ h; exact mul_left_cancel h
          · intro σ hσ
            obtain ⟨hsa, hrest⟩ := (Finset.mem_filter.mp hσ).2
            refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · change τ (σ a) = b; rw [hsa]; exact Equiv.swap_apply_left a b
            · intro u hu
              obtain ⟨y, hy, hyeq⟩ := Finset.mem_map.mp (hrest u hu)
              have : (τ * σ) u = y := by
                change τ (σ u) = y
                rw [← hyeq]; change τ (τ y) = y; exact Equiv.swap_apply_self a b y
              rwa [this]
            · rw [← mul_assoc]; simp [τ]
        rw [hcount_swap]
        let T' := Finset.univ.filter fun j : Fin m => a.succAbove j ∈ (T.erase b).map τ.toEmbedding
        let S'' := Finset.univ.filter fun j : Fin m => a.succAbove j ∈ S'
        have ha_not_T' : a ∉ (T.erase b).map τ.toEmbedding := by
          intro h
          obtain ⟨y, hy, hyeq⟩ := Finset.mem_map.mp h
          have : y = b := by
            have := congrArg τ hyeq
            change τ (τ y) = τ a at this
            simp [τ] at this
            exact this
          subst this
          exact (Finset.mem_erase.mp hy).1 rfl
        have hS''_card : S''.card = S.card - 1 := by
          have : S''.map a.succAboveEmb = S' := by
            ext x
            simp only [Finset.mem_map, S'', Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.succAboveEmb_apply]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hx
              have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxa
              exact ⟨j, hx, rfl⟩
          rw [← hS'_card, ← this, Finset.card_map]
        have hT'_card : T'.card = T.card - 1 := by
          have : T'.map a.succAboveEmb = (T.erase b).map τ.toEmbedding := by
            ext x
            simp only [Finset.mem_map, T', Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.succAboveEmb_apply]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hx
              have hxa : x ≠ a := fun h => ha_not_T' (h ▸ (Finset.mem_map.mpr hx))
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxa
              exact ⟨j, hx, rfl⟩
          rw [← Finset.card_erase_of_mem hbT, ← Finset.card_map τ.toEmbedding, ← this,
            Finset.card_map]
        let lift : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := fun ρ =>
          { toFun := fun x =>
              if hx : x = a then a
              else a.succAbove (ρ (Classical.choose (Fin.exists_succAbove_eq hx)))
            invFun := fun x =>
              if hx : x = a then a
              else a.succAbove (ρ.symm (Classical.choose (Fin.exists_succAbove_eq hx)))
            left_inv := fun x => by
              by_cases hx : x = a
              · simp [hx]
              · have hne : a.succAbove (ρ (Classical.choose (Fin.exists_succAbove_eq hx))) ≠ a :=
                  Fin.succAbove_ne a _
                simp only [hx, dite_false, hne]
                have hch := Classical.choose_spec (Fin.exists_succAbove_eq hne)
                rw [Fin.succAbove_right_injective hch, Equiv.symm_apply_apply]
                exact Classical.choose_spec (Fin.exists_succAbove_eq hx)
            right_inv := fun x => by
              by_cases hx : x = a
              · simp [hx]
              · have hne : a.succAbove (ρ.symm (Classical.choose (Fin.exists_succAbove_eq hx))) ≠ a :=
                  Fin.succAbove_ne a _
                simp only [hx, dite_false, hne]
                have hch := Classical.choose_spec (Fin.exists_succAbove_eq hne)
                rw [Fin.succAbove_right_injective hch, Equiv.apply_symm_apply]
                exact Classical.choose_spec (Fin.exists_succAbove_eq hx) }
        have hlift_succ : ∀ (ρ : Equiv.Perm (Fin m)) (j : Fin m),
            lift ρ (a.succAbove j) = a.succAbove (ρ j) := by
          intro ρ j
          have hne : a.succAbove j ≠ a := Fin.succAbove_ne a j
          change (if hx : a.succAbove j = a then a else _) = _
          simp only [hne, dite_false]
          rw [Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))]
        have hperm_eq :
            (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) =>
              σ a = a ∧ ∀ u ∈ S', σ u ∈ (T.erase b).map τ.toEmbedding).card =
            (Finset.univ.filter fun ρ : Equiv.Perm (Fin m) => ∀ j ∈ S'', ρ j ∈ T').card := by
          symm
          refine Finset.card_bij (fun ρ _ => lift ρ) ?_ ?_ ?_
          · intro ρ hρ
            have hmaps := (Finset.mem_filter.mp hρ).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [lift], ?_⟩
            intro u hu
            have hua : u ≠ a := (Finset.mem_erase.mp hu).1
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hua
            rw [hlift_succ]
            have hj : j ∈ S'' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
            exact (Finset.mem_filter.mp (hmaps j hj)).2
          · intro ρ1 _ ρ2 _ h
            ext j
            have := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ (a.succAbove j)) h
            rw [hlift_succ, hlift_succ] at this
            exact congrArg Fin.val (Fin.succAbove_right_injective this)
          · intro σ hσ
            obtain ⟨hsa, hrest⟩ := (Finset.mem_filter.mp hσ).2
            have hne1 : ∀ j : Fin m, σ (a.succAbove j) ≠ a := fun j h =>
              Fin.succAbove_ne a j (σ.injective (h.trans hsa.symm))
            have hne2 : ∀ j : Fin m, σ.symm (a.succAbove j) ≠ a := fun j h =>
              Fin.succAbove_ne a j (by
                have := congrArg σ h; simp [hsa] at this)
            let ρ : Equiv.Perm (Fin m) :=
              { toFun := fun j => Classical.choose (Fin.exists_succAbove_eq (hne1 j))
                invFun := fun j => Classical.choose (Fin.exists_succAbove_eq (hne2 j))
                left_inv := fun j => by
                  apply Fin.succAbove_right_injective (p := a)
                  rw [Classical.choose_spec (Fin.exists_succAbove_eq (hne2 _)),
                    Classical.choose_spec (Fin.exists_succAbove_eq (hne1 _))]
                  exact σ.symm_apply_apply _
                right_inv := fun j => by
                  apply Fin.succAbove_right_injective (p := a)
                  rw [Classical.choose_spec (Fin.exists_succAbove_eq (hne1 _)),
                    Classical.choose_spec (Fin.exists_succAbove_eq (hne2 _))]
                  exact σ.apply_symm_apply _ }
            have hρ_spec : ∀ j, a.succAbove (ρ j) = σ (a.succAbove j) := fun j =>
              Classical.choose_spec (Fin.exists_succAbove_eq (hne1 j))
            refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · intro j hj
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hρ_spec]
              exact hrest _ (Finset.mem_filter.mp hj).2
            · ext x
              by_cases hx : x = a
              · subst hx; simp [lift, hsa]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
                rw [hlift_succ, hρ_spec]
        rw [hperm_eq, ih S'' T', hS''_card, hT'_card,
          show m - (S.card - 1) = m + 1 - S.card by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hdesc : T.card * Nat.descFactorial (T.card - 1) (S.card - 1) =
          Nat.descFactorial T.card S.card := by
        cases hTc : T.card with
        | zero =>
          cases hSc : S.card with
          | zero => omega
          | succ k => simp [Nat.descFactorial_succ]
        | succ t =>
          cases hSc : S.card with
          | zero => omega
          | succ k =>
            simp only [Nat.add_sub_cancel]
            exact (Nat.succ_descFactorial_succ t k).symm
      calc T.card * ((m + 1 - S.card).factorial * Nat.descFactorial (T.card - 1) (S.card - 1))
          = (m + 1 - S.card).factorial * (T.card * Nat.descFactorial (T.card - 1) (S.card - 1)) := by
            ring
        _ = (m + 1 - S.card).factorial * Nat.descFactorial T.card S.card := by rw [hdesc]

/-- Probability bound: `P[π(S) ⊆ T] ≤ (|T| / n) ^ |S|`. -/
theorem perm_mapsTo_prob_le {n : ℕ} (hn : 1 ≤ n) (S T : Finset (Fin n)) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ u ∈ S, π u ∈ T).card : ℝ) ≤
      (n.factorial : ℝ) * ((T.card : ℝ) / (n : ℝ)) ^ S.card := by
  rw [card_perm_mapsTo]
  by_cases hST : T.card < S.card
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hST]
    simp only [mul_zero, Nat.cast_zero]
    positivity
  · push_neg at hST
    have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hTn : T.card ≤ n := by simpa using Finset.card_le_univ T
    -- `(n - s)! * T.descFactorial s ≤ n! * (T / n)^s`, i.e.
    -- `T.descFactorial s * n^s ≤ T^s * n.descFactorial s`
    have hnat : Nat.descFactorial T.card S.card * n ^ S.card ≤
        T.card ^ S.card * Nat.descFactorial n S.card := by
      rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
      calc (∏ i ∈ Finset.range S.card, (T.card - i)) * n ^ S.card
          = ∏ i ∈ Finset.range S.card, (T.card - i) * n := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range S.card, T.card * (n - i) := by
            apply Finset.prod_le_prod'
            intro i hi
            have hiS : i < S.card := Finset.mem_range.mp hi
            have hiT : i ≤ T.card := by omega
            have hin : i ≤ n := by omega
            zify [hiT, hin]
            nlinarith
        _ = T.card ^ S.card * ∏ i ∈ Finset.range S.card, (n - i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hfac : (n - S.card).factorial * Nat.descFactorial n S.card = n.factorial := by
      have := Nat.factorial_mul_descFactorial hSn
      simpa [mul_comm] using this
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ S.card := pow_pos (Nat.cast_pos.mpr (by omega)) _
    rw [div_pow, mul_div_assoc', le_div_iff₀ hn_pos]
    have hmul := Nat.mul_le_mul_left (n - S.card).factorial hnat
    rw [← mul_assoc] at hmul
    calc (((n - S.card).factorial * Nat.descFactorial T.card S.card : ℕ) : ℝ) * (n : ℝ) ^ S.card
        = (((n - S.card).factorial * Nat.descFactorial T.card S.card * n ^ S.card : ℕ) : ℝ) := by
          push_cast; ring
      _ ≤ (((n - S.card).factorial * (T.card ^ S.card * Nat.descFactorial n S.card) : ℕ) : ℝ) := by
          exact_mod_cast hmul
      _ = (n.factorial : ℝ) * (T.card : ℝ) ^ S.card := by
          rw [show (n - S.card).factorial * (T.card ^ S.card * Nat.descFactorial n S.card) =
              ((n - S.card).factorial * Nat.descFactorial n S.card) * T.card ^ S.card by ring,
            hfac]
          push_cast; ring

/-- Moment generating function bound for a single uniform matching. -/
theorem mgf_single_matching {n : ℕ} (hn : 1 ≤ n) (U T : Finset (Fin n))
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ π : Equiv.Perm (Fin n), (1 + x) ^ (U.filter fun u => π u ∈ T).card ≤
      (n.factorial : ℝ) * (1 + ((T.card : ℝ) / (n : ℝ)) * x) ^ U.card := by
  classical
  have hexp : ∀ π : Equiv.Perm (Fin n),
      (1 + x) ^ (U.filter fun u => π u ∈ T).card =
        ∑ S ∈ U.powerset, x ^ S.card * if (∀ u ∈ S, π u ∈ T) then (1 : ℝ) else 0 := by
    intro π
    calc (1 + x) ^ (U.filter fun u => π u ∈ T).card
        = ∏ u ∈ U, (1 + if π u ∈ T then x else 0) := by
          have h1 : ∀ u ∈ U, (1 + if π u ∈ T then x else 0) = if π u ∈ T then 1 + x else 1 := by
            intro u _; split_ifs <;> ring
          rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
            one_pow, mul_one]
      _ = ∑ S ∈ U.powerset, ∏ u ∈ S, (if π u ∈ T then x else 0) := by
          rw [Finset.prod_one_add]
      _ = ∑ S ∈ U.powerset, x ^ S.card * if (∀ u ∈ S, π u ∈ T) then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro S _
          by_cases h : ∀ u ∈ S, π u ∈ T
          · rw [if_pos h, mul_one]
            calc ∏ u ∈ S, (if π u ∈ T then x else 0)
                = ∏ _u ∈ S, x := Finset.prod_congr rfl fun u hu => if_pos (h u hu)
              _ = x ^ S.card := Finset.prod_const x
          · push_neg at h
            obtain ⟨u0, hu0, hnot⟩ := h
            rw [if_neg (by push_neg; exact ⟨u0, hu0, hnot⟩), mul_zero]
            exact Finset.prod_eq_zero hu0 (if_neg hnot)
  calc ∑ π : Equiv.Perm (Fin n), (1 + x) ^ (U.filter fun u => π u ∈ T).card
      = ∑ π : Equiv.Perm (Fin n),
          ∑ S ∈ U.powerset, x ^ S.card * if (∀ u ∈ S, π u ∈ T) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun π _ => hexp π
    _ = ∑ S ∈ U.powerset,
          x ^ S.card * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            ∀ u ∈ S, π u ∈ T).card : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro S _
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ ≤ ∑ S ∈ U.powerset,
          x ^ S.card * ((n.factorial : ℝ) * ((T.card : ℝ) / (n : ℝ)) ^ S.card) :=
        Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (perm_mapsTo_prob_le hn S T) (pow_nonneg hx _)
    _ = (n.factorial : ℝ) * ∑ S ∈ U.powerset, (((T.card : ℝ) / (n : ℝ)) * x) ^ S.card := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro S _
        rw [mul_pow]; ring
    _ = (n.factorial : ℝ) * (1 + ((T.card : ℝ) / (n : ℝ)) * x) ^ U.card := by
        congr 1
        rw [← Finset.prod_const, Finset.prod_one_add]
        apply Finset.sum_congr rfl; intro S _
        simp [Finset.prod_const]

/-- **Lemma `lem:matching-cut` (Random-Matching Cut Expansion).** -/
theorem lem_matching_cut {τX αX τZ αZ γ : ℝ} {Δ n : ℕ}
    (hτX0 : 0 ≤ τX) (hτXα : τX < αX) (hαX1 : αX < 1)
    (hτZ0 : 0 ≤ τZ) (hτZα : τZ < αZ) (hαZ1 : αZ < 1)
    (hγ : 0 < γ)
    (hΔ : 6 * Real.log 2 / (γ * (min (αX - τX) (αZ - τZ)) ^ 2) < (Δ : ℝ))
    (hn : 1 ≤ n) :
    ∃ π : Fin Δ → Equiv.Perm (Fin n),
      (∀ U T : Finset (Fin n), γ * (n : ℝ) ≤ (U.card : ℝ) → (T.card : ℝ) ≤ τX * (n : ℝ) →
        (matchingCutCount π U T : ℝ) < αX * (Δ : ℝ) * (U.card : ℝ)) ∧
      (∀ U T : Finset (Fin n), γ * (n : ℝ) ≤ (U.card : ℝ) → (T.card : ℝ) ≤ τZ * (n : ℝ) →
        (matchingCutCount π U T : ℝ) < αZ * (Δ : ℝ) * (U.card : ℝ)) := by
  classical
  set θmin := min (αX - τX) (αZ - τZ)
  have hθmin_pos : 0 < θmin := lt_min (by linarith) (by linarith)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let total : ℝ := (n.factorial : ℝ) ^ Δ
  have htotal_pos : 0 < total := pow_pos hfac_pos Δ
  -- Single-sector bad-pair count bound
  have hbad_sector : ∀ (τ α : ℝ), 0 ≤ τ → τ < α → α < 1 → θmin ≤ α - τ →
      ∀ (U T : Finset (Fin n)), γ * (n : ℝ) ≤ (U.card : ℝ) → (T.card : ℝ) ≤ τ * (n : ℝ) →
      ((Finset.univ.filter fun π : Fin Δ → Equiv.Perm (Fin n) =>
        α * (Δ : ℝ) * (U.card : ℝ) ≤ (matchingCutCount π U T : ℝ)).card : ℝ) ≤
      total * Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ)) := by
    intro τ α hτ0 hτα hα1 hθle U T hU hT
    set θ := α - τ
    have hθpos : 0 < θ := by linarith
    set p : ℝ := (T.card : ℝ) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_le : p ≤ τ := (div_le_iff₀ hn_pos).mpr hT
    have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    -- Markov inequality with `x = θ`
    have hmarkov :
        ((Finset.univ.filter fun π : Fin Δ → Equiv.Perm (Fin n) =>
          α * (Δ : ℝ) * (U.card : ℝ) ≤ (matchingCutCount π U T : ℝ)).card : ℝ) *
          (1 + θ) ^ (α * (Δ : ℝ) * (U.card : ℝ)) ≤
        ∑ π : Fin Δ → Equiv.Perm (Fin n), (1 + θ) ^ (matchingCutCount π U T) := by
      calc _ = ∑ π ∈ Finset.univ.filter (fun π : Fin Δ → Equiv.Perm (Fin n) =>
              α * (Δ : ℝ) * (U.card : ℝ) ≤ (matchingCutCount π U T : ℝ)),
              (1 + θ) ^ (α * (Δ : ℝ) * (U.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ π ∈ Finset.univ.filter (fun π : Fin Δ → Equiv.Perm (Fin n) =>
              α * (Δ : ℝ) * (U.card : ℝ) ≤ (matchingCutCount π U T : ℝ)),
              (1 + θ) ^ (matchingCutCount π U T) := by
            apply Finset.sum_le_sum; intro π hπ
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Finset.mem_filter.mp hπ).2
        _ ≤ ∑ π : Fin Δ → Equiv.Perm (Fin n), (1 + θ) ^ (matchingCutCount π U T) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro π; exact pow_nonneg (by linarith) _
    -- Factorization across `Δ` independent matchings
    have hmgf : ∑ π : Fin Δ → Equiv.Perm (Fin n), (1 + θ) ^ (matchingCutCount π U T) ≤
        total * (1 + p * θ) ^ (Δ * U.card) := by
      calc ∑ π : Fin Δ → Equiv.Perm (Fin n), (1 + θ) ^ (matchingCutCount π U T)
          = ∑ π : Fin Δ → Equiv.Perm (Fin n),
              ∏ i : Fin Δ, (1 + θ) ^ (U.filter fun u => π i u ∈ T).card := by
            apply Finset.sum_congr rfl; intro π _
            rw [matchingCutCount, Finset.prod_pow_eq_pow_sum]
        _ = ∏ _i : Fin Δ, ∑ σ : Equiv.Perm (Fin n),
              (1 + θ) ^ (U.filter fun u => σ u ∈ T).card := by
            rw [Fintype.prod_sum]
        _ ≤ ∏ _i : Fin Δ, ((n.factorial : ℝ) * (1 + p * θ) ^ U.card) := by
            let s := ∑ σ : Equiv.Perm (Fin n), (1 + θ) ^ (U.filter fun u => σ u ∈ T).card
            have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => pow_nonneg (by linarith) _
            have hle : s ≤ (n.factorial : ℝ) * (1 + p * θ) ^ U.card := mgf_single_matching hn U T hθpos.le
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_pow_left₀ hs_nn hle Δ
        _ = total * (1 + p * θ) ^ (Δ * U.card) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
              mul_comm U.card Δ]
    have hden_pos : 0 < (1 + θ) ^ (α * (Δ : ℝ) * (U.card : ℝ)) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hlog_step : Real.log (1 + p * θ) - α * Real.log (1 + θ) ≤ -(θ ^ 2 / 2) := by
      have h1 := log_one_add_le_self (mul_nonneg hp0 hθpos.le)
      have h2 := sub_sq_div_two_le_log_one_add hθpos.le
      nlinarith
    have hratio : (1 + p * θ) ^ (Δ * U.card) / (1 + θ) ^ (α * (Δ : ℝ) * (U.card : ℝ)) ≤
        Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ)) := by
      rw [← Real.exp_log (div_pos (pow_pos (by nlinarith) _) hden_pos)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_div (pow_pos (by nlinarith) _).ne' hden_pos.ne',
        Real.log_pow, Real.log_rpow (by linarith)]
      have hDU : (Δ * U.card : ℕ) = (Δ : ℝ) * (U.card : ℝ) := by push_cast; ring
      calc ((Δ * U.card : ℕ) : ℝ) * Real.log (1 + p * θ) -
            α * (Δ : ℝ) * (U.card : ℝ) * Real.log (1 + θ)
          = (Δ : ℝ) * (U.card : ℝ) * (Real.log (1 + p * θ) - α * Real.log (1 + θ)) := by
            push_cast; ring
        _ ≤ (Δ : ℝ) * (U.card : ℝ) * (-(θ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hlog_step (by positivity)
        _ = -(1 / 2) * (Δ : ℝ) * (U.card : ℝ) * θ ^ 2 := by ring
        _ ≤ -(1 / 2) * (Δ : ℝ) * (γ * (n : ℝ)) * θmin ^ 2 := by
            have hθsq : θmin ^ 2 ≤ θ ^ 2 := by nlinarith
            have : (γ * (n : ℝ)) * θmin ^ 2 ≤ (U.card : ℝ) * θ ^ 2 :=
              mul_le_mul hU hθsq (sq_nonneg _) (by positivity)
            nlinarith
        _ = -(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ) := by ring
    rw [← le_div_iff₀ hden_pos] at hmarkov
    exact hmarkov.trans ((div_le_div_of_nonneg_right hmgf hden_pos.le).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hratio htotal_pos.le))
  -- Union bound over all `(U, T)` and both sectors
  let badX (p : Finset (Fin n) × Finset (Fin n)) : Finset (Fin Δ → Equiv.Perm (Fin n)) :=
    if γ * (n : ℝ) ≤ (p.1.card : ℝ) ∧ (p.2.card : ℝ) ≤ τX * (n : ℝ) then
      Finset.univ.filter fun π => αX * (Δ : ℝ) * (p.1.card : ℝ) ≤ (matchingCutCount π p.1 p.2 : ℝ)
    else ∅
  let badZ (p : Finset (Fin n) × Finset (Fin n)) : Finset (Fin Δ → Equiv.Perm (Fin n)) :=
    if γ * (n : ℝ) ≤ (p.1.card : ℝ) ∧ (p.2.card : ℝ) ≤ τZ * (n : ℝ) then
      Finset.univ.filter fun π => αZ * (Δ : ℝ) * (p.1.card : ℝ) ≤ (matchingCutCount π p.1 p.2 : ℝ)
    else ∅
  let allBad := Finset.univ.biUnion badX ∪ Finset.univ.biUnion badZ
  have hallBad_lt : (allBad.card : ℝ) < total := by
    have hcard_pairs : (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).card = 4 ^ n := by
      simp [Fintype.card_prod, Fintype.card_finset, show 2 ^ n * 2 ^ n = 4 ^ n by
        rw [← mul_pow]; norm_num]
    have hsumX : ((Finset.univ.biUnion badX).card : ℝ) ≤
        (4 : ℝ) ^ n * (total * Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ))) := by
      calc ((Finset.univ.biUnion badX).card : ℝ)
          ≤ ∑ p : Finset (Fin n) × Finset (Fin n), ((badX p).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _p : Finset (Fin n) × Finset (Fin n),
              total * Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ)) := by
            apply Finset.sum_le_sum; intro p _
            dsimp [badX]; split_ifs with h
            · exact hbad_sector τX αX hτX0 hτXα hαX1 (min_le_left _ _) p.1 p.2 h.1 h.2
            · simp; positivity
        _ = (4 : ℝ) ^ n * (total * Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ))) := by
            rw [Finset.sum_const, hcard_pairs, nsmul_eq_mul]; push_cast; rfl
    have hsumZ : ((Finset.univ.biUnion badZ).card : ℝ) ≤
        (4 : ℝ) ^ n * (total * Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ))) := by
      calc ((Finset.univ.biUnion badZ).card : ℝ)
          ≤ ∑ p : Finset (Fin n) × Finset (Fin n), ((badZ p).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _p : Finset (Fin n) × Finset (Fin n),
              total * Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ)) := by
            apply Finset.sum_le_sum; intro p _
            dsimp [badZ]; split_ifs with h
            · exact hbad_sector τZ αZ hτZ0 hτZα hαZ1 (min_le_right _ _) p.1 p.2 h.1 h.2
            · simp; positivity
        _ = (4 : ℝ) ^ n * (total * Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ))) := by
            rw [Finset.sum_const, hcard_pairs, nsmul_eq_mul]; push_cast; rfl
    have hunion : (allBad.card : ℝ) ≤
        ((Finset.univ.biUnion badX).card : ℝ) + ((Finset.univ.biUnion badZ).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hlt1 : 2 * (4 : ℝ) ^ n * Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ)) < 1 := by
      have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2le : (2 : ℝ) * (4 : ℝ) ^ n ≤ (8 : ℝ) ^ n := by
        calc (2 : ℝ) * (4 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (4 : ℝ) ^ n := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast Nat.le_self_pow (by omega : n ≠ 0) 2
          _ = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      have h8 : (8 : ℝ) ^ n = Real.exp ((3 * Real.log 2) * (n : ℝ)) := by
        rw [← Real.exp_log (show (0 : ℝ) < (8 : ℝ) ^ n by positivity), Real.log_pow,
          show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
        push_cast; ring_nf
      have hneg : 3 * Real.log 2 - (1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 < 0 := by
        rw [div_lt_iff₀ (by positivity)] at hΔ
        linarith
      calc 2 * (4 : ℝ) ^ n * Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ))
          ≤ Real.exp ((3 * Real.log 2) * (n : ℝ)) *
              Real.exp (-(1 / 2) * (Δ : ℝ) * γ * θmin ^ 2 * (n : ℝ)) := by
            rw [← h8]; exact mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
        _ = Real.exp ((3 * Real.log 2 - (1 / 2) * (Δ : ℝ) * γ * θmin ^ 2) * (n : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos hneg (by linarith))
        _ = 1 := Real.exp_zero
    nlinarith
  have hex_good : ∃ π : Fin Δ → Equiv.Perm (Fin n), π ∉ allBad := by
    by_contra hall
    push_neg at hall
    have : allBad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hcard : (allBad.card : ℝ) = total := by
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
      simp [total]
    linarith
  obtain ⟨π, hπ⟩ := hex_good
  refine ⟨π, ?_, ?_⟩
  · intro U T hU hT
    by_contra hge; push_neg at hge
    apply hπ
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(U, T), Finset.mem_univ _, ?_⟩)
    simp only [badX, hU, hT, and_self, ite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hge
  · intro U T hU hT
    by_contra hge; push_neg at hge
    apply hπ
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(U, T), Finset.mem_univ _, ?_⟩)
    simp only [badZ, hU, hT, and_self, ite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hge

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.MatchingCut
