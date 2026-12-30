import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SolvableSeries
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SwitchingCommon
import Mathlib.Data.Nat.Factors

/-!
# Theorem 2 & Corollary 1: Deterministic Subgroup-Coset Switching and Regular sd-MACs (`|X₁| ≤ 5`)

Formalizes Theorem 2 (`thm:det-coset`) and Corollary 1 (`cor:small-sdmac`) of
`mac-maximal-error-switching`:

* `detCosetMAC G S K`: deterministic left-coset switching MAC with output `(s, x K_s)`.
* `detCosetSwitching_solvable_subgroup`: Theorem 2(a), `cl C_max(W) = C_avg(W) = R_sw` for any
  finite solvable group `G` and arbitrary subgroups `K_s ≤ G`.
* `ChiefSeries G` & `exists_chiefSeries`: chief series existence for any finite group `G`.
* `detCosetSwitching_chief_series_normal`: Theorem 2(b), `cl C_max(W) = C_avg(W) = R_sw` for any
  finite group `G` (possibly non-solvable) and normal subgroups `K_s ⊴ G`.
* `IsRegularSdMac` & `regularSdMac_card_le_five`: Corollary 1, every regular sd-MAC with
  `|X₁| ≤ 5` satisfies `cl C_max(W) = C_avg(W)`.
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-! ### 1. Deterministic left-coset switching MAC and converse -/

section DetCosetDef

variable {G S : Type*} [Group G] [Fintype G] [Fintype S] [DecidableEq S]

/-- Deterministic output map `(x, s) ↦ ⟨s, x K_s⟩` of the left-coset switching MAC. -/
noncomputable def detCosetOut (K : S → Subgroup G) (p : G × S) : Σ s : S, G ⧸ K s :=
  ⟨p.2, QuotientGroup.mk p.1⟩

/-- The deterministic subgroup-coset switching MAC `W` with `X₁ = G`, `X₂ = S`, and output
    `(s, x K_s)`. -/
noncomputable def detCosetMAC (K : S → Subgroup G) :
    DMC (G × S) (Σ s : S, G ⧸ K s) := by
  classical
  exact
    { trans := fun x y => if y = detCosetOut K x then 1 else 0
      nonneg := fun _ _ => by split_ifs <;> norm_num
      sum_one := fun x => by simp }

/-- Per-state capacity `c_s = log₂ [G : K_s]` for deterministic left-coset switching. -/
noncomputable def detCosetRates (K : S → Subgroup G) (s : S) : ℝ :=
  Real.logb 2 ((K s).index : ℝ)

lemma detCosetRates_nonneg (K : S → Subgroup G) (s : S) : 0 ≤ detCosetRates K s := by
  unfold detCosetRates
  refine Real.logb_nonneg one_lt_two ?_
  have hpos : 0 < (K s).index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := K s))
  exact_mod_cast hpos

/-- **Converse for deterministic left-coset switching:**
    `macOperationalRegion (detCosetMAC K) ⊆ switchingRegion (detCosetRates K)`. -/
theorem detCosetMAC_converse (K : S → Subgroup G) :
    macOperationalRegion (detCosetMAC K) ⊆ switchingRegion (detCosetRates K) := by
  classical
  refine macOperationalRegion_subset_switchingRegion (detCosetMAC K) (detCosetRates K)
    ?_ (condMutualInfo_snd_le_shannonEntropy (detCosetMAC K))
  intro P Q
  set W := detCosetMAC K
  set J := W.joint (P.prod Q)
  -- `I(X; Y | S) ≤ H(Y | S) = ∑_s Q(s) H(Y | S = s) ≤ ∑_s Q(s) log₂ |G ⧸ K_s|`
  have hI_le : condMutualInfo (J.map (fun t => (t.1.1, t.2, t.1.2))) ≤
      condEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) := by
    set T := J.map (fun t => (t.1.1, t.2, t.1.2))
    have hnn := condEntropy_nonneg (T.map (fun t => (t.2.1, (t.1, t.2.2))))
    have heq_snd : (T.map (fun t => (t.2.1, (t.1, t.2.2)))).snd = T.map (fun t => (t.1, t.2.2)) := by
      apply probDist_ext; intro ⟨x, s⟩
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : (t.1, t.2.2) = (x, s)
      · rw [Finset.sum_eq_single t.2.1]
        · simp [h]
        · intro y _ hy; simp only [ite_eq_right_iff]; intro hEq
          exact absurd (congrArg Prod.fst hEq).symm hy
        · simp
      · rw [Finset.sum_eq_zero]
        · simp [h]
        · intro y _; simp only [ite_eq_right_iff]; intro hEq
          exact absurd (congrArg Prod.snd hEq) h
    have heq_id : shannonEntropy (T.map (fun t => (t.2.1, (t.1, t.2.2)))) = shannonEntropy T := by
      let eSwap : (G × (Σ s : S, G ⧸ K s) × S) ≃ ((Σ s : S, G ⧸ K s) × G × S) :=
        { toFun := fun t => (t.2.1, (t.1, t.2.2))
          invFun := fun t => (t.2.1, (t.1, t.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      unfold shannonEntropy
      rw [← Equiv.sum_comp eSwap]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hpmf : (T.map (fun t => (t.2.1, (t.1, t.2.2)))).pmf (eSwap t) = T.pmf t := by
        simp only [ProbDist.map]
        rw [Finset.sum_eq_single t]
        · simp [eSwap]
        · intro t' _ ht'; simp only [ite_eq_right_iff]; intro hEq
          exact absurd (eSwap.injective hEq) ht'
        · simp
      rw [hpmf]
    have heq_z : (T.map (fun t => (t.2.1, t.2.2))).snd = T.map (fun t => t.2.2) := by
      apply probDist_ext; intro s
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : t.2.2 = s
      · rw [Finset.sum_eq_single t.2.1]
        · simp [h]
        · intro y _ hy; simp only [ite_eq_right_iff]; intro hEq
          exact absurd (congrArg Prod.fst hEq).symm hy
        · simp
      · rw [Finset.sum_eq_zero]
        · simp [h]
        · intro y _; simp only [ite_eq_right_iff]; intro hEq
          exact absurd (congrArg Prod.snd hEq) h
    unfold condMutualInfo condEntropy at hnn ⊢
    rw [heq_snd, heq_id] at hnn
    rw [heq_z]
    linarith
  refine hI_le.trans ?_
  set PYS := (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))
  -- Compute `PYS.pmf (y, s)`: it is `0` unless `y.1 = s`, in which case it is `Q(s) * P_s(y.2)`
  have hPYS_pmf : ∀ (y : Σ s' : S, G ⧸ K s') (s : S),
      PYS.pmf (y, s) =
        if h : y.1 = s then
          Q.pmf s * ∑ x : G, if QuotientGroup.mk x = (h ▸ y.2 : G ⧸ K s) then P.pmf x else 0
        else 0 := by
    intro ⟨s', c⟩ s
    dsimp only [PYS, J]
    rw [map_comp_eq]
    simp only [ProbDist.map, ProbDist.prod, DMC.joint, Function.comp_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ x : G, ∀ s'' : S,
        ∑ y' : Σ s₀ : S, G ⧸ K s₀,
          (if (y', s'') = (⟨s', c⟩, s) then (P.pmf x * Q.pmf s'') * W.trans (x, s'') y' else 0) =
          if s'' = s ∧ detCosetOut K (x, s) = ⟨s', c⟩ then P.pmf x * Q.pmf s else 0 := by
      intro x s''
      by_cases hs : s'' = s
      · subst hs
        rw [Finset.sum_eq_single ⟨s', c⟩ (fun y' _ hy' => by simp [hy']) (by simp)]
        simp only [true_and, ↓reduceIte, W, detCosetMAC]
        by_cases hy : (⟨s', c⟩ : Σ s₀ : S, G ⧸ K s₀) = detCosetOut K (x, s'')
        · simp [hy]
        · simp [hy, Ne.symm hy]
      · simp only [hs, false_and, ↓reduceIte]
        exact Finset.sum_eq_zero fun y' _ => by simp [Prod.mk.injEq, hs]
    simp_rw [hinner]
    have hsum_s : ∀ x : G,
        ∑ s'' : S, (if s'' = s ∧ detCosetOut K (x, s) = ⟨s', c⟩ then P.pmf x * Q.pmf s else 0) =
          if detCosetOut K (x, s) = ⟨s', c⟩ then P.pmf x * Q.pmf s else 0 := by
      intro x
      rw [Finset.sum_eq_single s (fun s'' _ hs => by simp [hs]) (by simp)]
      simp
    simp_rw [hsum_s]
    by_cases h : s' = s
    · subst h
      simp only [↓reduceDIte, detCosetOut, Sigma.mk.injEq, heq_eq_eq, true_and]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : detCosetOut K (x, s) ≠ ⟨s', c⟩ := fun heq => h (congrArg Sigma.fst heq).symm
      simp [hne]
  have hPYS_snd : PYS.snd = Q := by
    apply probDist_ext; intro s
    simp only [ProbDist.snd, hPYS_pmf]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single s (fun s' _ hs' => Finset.sum_eq_zero fun c _ => by simp [hs']) (by simp)]
    simp only [↓reduceDIte, ← Finset.mul_sum]
    have hsum_c : ∑ c : G ⧸ K s, ∑ x : G, (if QuotientGroup.mk x = c then P.pmf x else 0) = 1 := by
      rw [Finset.sum_comm]
      calc ∑ x : G, ∑ c : G ⧸ K s, (if QuotientGroup.mk x = c then P.pmf x else 0)
          = ∑ x : G, P.pmf x := Finset.sum_congr rfl fun x _ => by simp
        _ = 1 := P.sum_one
    rw [hsum_c, mul_one]
  -- Evaluate `condEntropy PYS = ∑ s, Q(s) * H(Ps) ≤ ∑ s, Q(s) * log₂ |G ⧸ K s|`
  unfold condEntropy
  rw [hPYS_snd]
  unfold shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  let Ps : ProbDist (G ⧸ K s) :=
    { pmf := fun c => ∑ x : G, if QuotientGroup.mk x = c then P.pmf x else 0
      nonneg := fun c => Finset.sum_nonneg fun x _ => by split_ifs; exact P.nonneg x; exact le_rfl
      sum_one := by
        rw [Finset.sum_comm]
        calc ∑ x : G, ∑ c : G ⧸ K s, (if QuotientGroup.mk x = c then P.pmf x else 0)
            = ∑ x : G, P.pmf x := Finset.sum_congr rfl fun x _ => by simp
          _ = 1 := P.sum_one }
  have hHs_le : shannonEntropy Ps ≤ detCosetRates K s := by
    have hcard : Fintype.card (G ⧸ K s) = (K s).index := by
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    have hcard_pos : (0 : ℝ) < (Fintype.card (G ⧸ K s) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let unifC : ProbDist (G ⧸ K s) :=
      { pmf := fun _ => (1 : ℝ) / (Fintype.card (G ⧸ K s) : ℝ)
        nonneg := fun _ => by positivity
        sum_one := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard_pos.ne'] }
    have hkl : klDivergence Ps unifC = detCosetRates K s - shannonEntropy Ps := by
      unfold klDivergence shannonEntropy detCosetRates
      rw [← hcard]
      have hterm : ∀ c : G ⧸ K s,
          (if Ps.pmf c ≤ 0 then (0 : ℝ) else Ps.pmf c * log2 (Ps.pmf c / unifC.pmf c)) =
            Ps.pmf c * Real.logb 2 (Fintype.card (G ⧸ K s) : ℝ) - negPLogP (Ps.pmf c) := by
        intro c
        unfold negPLogP
        by_cases h0 : Ps.pmf c ≤ 0
        · have hp0 : Ps.pmf c = 0 := le_antisymm h0 (Ps.nonneg c)
          simp [h0, hp0]
        · have hpos : 0 < Ps.pmf c := lt_of_not_ge h0
          simp only [h0, ↓reduceIte, unifC, log2, Real.logb]
          have hdiv : Ps.pmf c / (1 / (Fintype.card (G ⧸ K s) : ℝ)) =
              Ps.pmf c * (Fintype.card (G ⧸ K s) : ℝ) := by field_simp [hcard_pos.ne']
          rw [hdiv, Real.log_mul hpos.ne' hcard_pos.ne']
          ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Ps.sum_one, one_mul]
    have hnn := klDivergence_nonneg Ps unifC (fun c hc => by exfalso; simp [unifC, hcard_pos.ne'] at hc)
    linarith
  have hrow : (∑ y : Σ s' : S, G ⧸ K s', negPLogP (PYS.pmf (y, s))) - negPLogP (Q.pmf s) =
      Q.pmf s * shannonEntropy Ps := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single s
      (fun s' _ hs' => Finset.sum_eq_zero fun c _ => by simp [hPYS_pmf, hs', negPLogP]) (by simp)]
    simp only [hPYS_pmf, ↓reduceDIte]
    change (∑ c : G ⧸ K s, negPLogP (Q.pmf s * Ps.pmf c)) - negPLogP (Q.pmf s) =
      Q.pmf s * (∑ c : G ⧸ K s, negPLogP (Ps.pmf c))
    unfold negPLogP
    by_cases hq : Q.pmf s = 0
    · simp [hq]
    · have hq_pos : 0 < Q.pmf s := lt_of_le_of_ne (Q.nonneg s) (Ne.symm hq)
      have hq_notle : ¬ Q.pmf s ≤ 0 := not_le.mpr hq_pos
      simp only [hq_notle, ↓reduceIte]
      have hterm : ∀ c : G ⧸ K s,
          (if Q.pmf s * Ps.pmf c ≤ 0 then (0 : ℝ) else -(Q.pmf s * Ps.pmf c) * log2 (Q.pmf s * Ps.pmf c)) =
          Q.pmf s * (if Ps.pmf c ≤ 0 then (0 : ℝ) else -Ps.pmf c * log2 (Ps.pmf c)) +
          Ps.pmf c * (-Q.pmf s * log2 (Q.pmf s)) := by
        intro c
        by_cases hp : Ps.pmf c ≤ 0
        · have hp0 : Ps.pmf c = 0 := le_antisymm hp (Ps.nonneg c)
          simp [hp, hp0]
        · have hp_pos : 0 < Ps.pmf c := lt_of_not_ge hp
          have hqp_notle : ¬ Q.pmf s * Ps.pmf c ≤ 0 := not_le.mpr (mul_pos hq_pos hp_pos)
          simp only [hp, hqp_notle, ↓reduceIte, log2]
          rw [Real.log_mul hq_pos.ne' hp_pos.ne']
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Ps.sum_one, one_mul]
      ring
  rw [hrow]
  exact mul_le_mul_of_nonneg_left hHs_le (Q.nonneg s)

end DetCosetDef

/-! ### 2. Theorem 2(a): Solvable Group, Arbitrary Subgroups -/

section DetCosetSolvable

/-- For a normal series `ser : ElemAbelianSeries G` and any subgroup `K ≤ G`, the image
    `D_j := (K ∩ G_j) G_{j+1} / G_{j+1}` as a subgroup of `ser.layer j`. -/
def ElemAbelianSeries.cosetKernel {G : Type*} [Group G] (ser : ElemAbelianSeries G)
    (K : Subgroup G) (j : Fin ser.len) : Subgroup (ser.layer j) :=
  ((K.subgroupOf (ser.sub j.castSucc)).map
    (QuotientGroup.mk' ((ser.sub j.succ).subgroupOf (ser.sub j.castSucc))))

/-- **Index telescoping (Second Isomorphism Theorem, eq. (6)):**
    `∏_{j=0}^{ℓ-1} |V_j / D_j| = [G : K]` for any `ElemAbelianSeries G` and any subgroup `K ≤ G`. -/
theorem ElemAbelianSeries.coset_index_telescope {G : Type*} [Group G] [Fintype G]
    (ser : ElemAbelianSeries G) (K : Subgroup G) :
    (∏ j : Fin ser.len, Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j))) = K.index := by
  classical
  -- Show for each `j`, `|V_j / D_j| * |K ∩ G_j| * |G_{j+1}| = |G_j| * |K ∩ G_{j+1}|`.
  have hstep : ∀ j : Fin ser.len,
      Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) *
        Fintype.card (K ⊓ ser.sub j.castSucc : Subgroup G) *
        Fintype.card (ser.sub j.succ) =
      Fintype.card (ser.sub j.castSucc) *
        Fintype.card (K ⊓ ser.sub j.succ : Subgroup G) := by
    intro j
    -- `|V_j / D_j| * |D_j| = |V_j|` and `|V_j| * |G_{j+1}| = |G_j|`
    let N_j : Subgroup (ser.sub j.castSucc) := (ser.sub j.succ).subgroupOf (ser.sub j.castSucc)
    have hV_card : Fintype.card (ser.layer j) * Fintype.card (ser.sub j.succ) =
        Fintype.card (ser.sub j.castSucc) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N_j
      have hN_card : Fintype.card N_j = Fintype.card (ser.sub j.succ) := by
        refine Fintype.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, ser.antitone j y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      simp only [Nat.card_eq_fintype_card] at h1
      rw [hN_card] at h1
      exact h1.symm
    have hD_quot : Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) *
        Fintype.card (ser.cosetKernel K j) = Fintype.card (ser.layer j) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (ser.cosetKernel K j)
      simpa [Nat.card_eq_fintype_card] using h1.symm
    -- By First Isomorphism Theorem on `mk' N_j` restricted to `K.subgroupOf (G_j)`:
    -- `|D_j| * |K ∩ G_{j+1}| = |K ∩ G_j|`
    have hD_card : Fintype.card (ser.cosetKernel K j) *
        Fintype.card (K ⊓ ser.sub j.succ : Subgroup G) =
        Fintype.card (K ⊓ ser.sub j.castSucc : Subgroup G) := by
      let φ : (K ⊓ ser.sub j.castSucc : Subgroup G) →* ser.layer j :=
        (QuotientGroup.mk' N_j).comp
          { toFun := fun x => ⟨x.1, x.2.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
      have hrange : φ.range = ser.cosetKernel K j := by
        ext v
        simp only [MonoidHom.mem_range, ElemAbelianSeries.cosetKernel, Subgroup.mem_map,
          Subgroup.mem_subgroupOf, QuotientGroup.mk'_apply]
        constructor
        · rintro ⟨⟨x, hxK, hxG⟩, rfl⟩
          exact ⟨⟨x, hxG⟩, hxK, rfl⟩
        · rintro ⟨⟨x, hxG⟩, hxK, rfl⟩
          exact ⟨⟨x, hxK, hxG⟩, rfl⟩
      have hker_card : Fintype.card φ.ker = Fintype.card (K ⊓ ser.sub j.succ : Subgroup G) := by
        refine Fintype.card_congr
          { toFun := fun x =>
              ⟨x.1.1, x.1.2.1, by
                have hx := x.2
                rw [MonoidHom.mem_ker] at hx
                exact (QuotientGroup.eq_one_iff (N := N_j) ⟨x.1.1, x.1.2.2⟩).mp hx⟩
            invFun := fun y =>
              ⟨⟨y.1, y.2.1, ser.antitone j y.2.2⟩, by
                rw [MonoidHom.mem_ker]
                exact (QuotientGroup.eq_one_iff (N := N_j) ⟨y.1, ser.antitone j y.2.2⟩).mpr y.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hiso := QuotientGroup.quotientKerEquivRange φ
      have hcard_iso : Fintype.card ((K ⊓ ser.sub j.castSucc : Subgroup G) ⧸ φ.ker) =
          Fintype.card (ser.cosetKernel K j) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hrange]
        exact Nat.card_congr hiso.toEquiv
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      simp only [Nat.card_eq_fintype_card] at hlag
      rw [hcard_iso, hker_card] at hlag
      exact hlag.symm
    have hD_pos : 0 < Fintype.card (ser.cosetKernel K j) := Fintype.card_pos
    have hmul : Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) *
        Fintype.card (K ⊓ ser.sub j.castSucc : Subgroup G) *
        Fintype.card (ser.sub j.succ) * Fintype.card (ser.cosetKernel K j) =
      Fintype.card (ser.sub j.castSucc) *
        Fintype.card (K ⊓ ser.sub j.succ : Subgroup G) * Fintype.card (ser.cosetKernel K j) := by
      calc _ = (Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) *
                  Fintype.card (ser.cosetKernel K j)) *
                Fintype.card (ser.sub j.succ) *
                Fintype.card (K ⊓ ser.sub j.castSucc : Subgroup G) := by ring
        _ = Fintype.card (ser.sub j.castSucc) *
              Fintype.card (K ⊓ ser.sub j.castSucc : Subgroup G) := by
            rw [hD_quot, hV_card]
        _ = Fintype.card (ser.sub j.castSucc) *
              (Fintype.card (ser.cosetKernel K j) * Fintype.card (K ⊓ ser.sub j.succ : Subgroup G)) := by
            rw [hD_card]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_right hD_pos hmul
  -- Telescope across `k = 0, ..., ser.len`
  have htele : ∀ k : ℕ, (hk : k ≤ ser.len) →
      (∏ j : Fin ser.len, if j.val < k then Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) else 1) *
        Fintype.card (K ⊓ ser.sub 0 : Subgroup G) *
        Fintype.card (ser.sub ⟨k, Nat.lt_succ_of_le hk⟩) =
      Fintype.card (ser.sub 0) *
        Fintype.card (K ⊓ ser.sub ⟨k, Nat.lt_succ_of_le hk⟩ : Subgroup G) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.prod_const_one, one_mul]
      exact mul_comm _ _
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin ser.len := ⟨k, hk⟩
      have hprod_step :
          (∏ j : Fin ser.len, if j.val < k + 1 then Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) else 1) =
          (∏ j : Fin ser.len, if j.val < k then Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) else 1) *
            Fintype.card ((ser.layer j₀) ⧸ (ser.cosetKernel K j₀)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        have hj0_lt : j₀.val < k + 1 := by simp [j₀]
        have hj0_nlt : ¬ (j₀.val < k) := by simp [j₀]
        simp only [hj0_lt, hj0_nlt, ↓reduceIte, one_mul]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j.val ≠ k := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ (j.val < k + 1) := by omega
          simp [hlt, hlt']
      rw [hprod_step]
      have hst := hstep j₀
      have hpos : 0 < Fintype.card (ser.sub j₀.castSucc) *
          Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G) :=
        Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have hmul :
          ((∏ j : Fin ser.len, if j.val < k then Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) else 1) *
            Fintype.card ((ser.layer j₀) ⧸ (ser.cosetKernel K j₀)) *
            Fintype.card (K ⊓ ser.sub 0 : Subgroup G) *
            Fintype.card (ser.sub ⟨k + 1, Nat.lt_succ_of_le hk⟩)) *
          (Fintype.card (ser.sub j₀.castSucc) * Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G)) =
          (Fintype.card (ser.sub 0) *
            Fintype.card (K ⊓ ser.sub ⟨k + 1, Nat.lt_succ_of_le hk⟩ : Subgroup G)) *
          (Fintype.card (ser.sub j₀.castSucc) * Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G)) := by
        have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (ser.len + 1)) = j₀.castSucc := rfl
        have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (ser.len + 1)) = j₀.succ := rfl
        rw [hcast] at ihk
        rw [hsucc]
        calc _ = ((∏ j : Fin ser.len, if j.val < k then Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) else 1) *
                    Fintype.card (K ⊓ ser.sub 0 : Subgroup G) * Fintype.card (ser.sub j₀.castSucc)) *
                  (Fintype.card ((ser.layer j₀) ⧸ (ser.cosetKernel K j₀)) *
                    Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G) * Fintype.card (ser.sub j₀.succ)) := by ring
          _ = (Fintype.card (ser.sub 0) * Fintype.card (K ⊓ ser.sub j₀.castSucc : Subgroup G)) *
              (Fintype.card (ser.sub j₀.castSucc) * Fintype.card (K ⊓ ser.sub j₀.succ : Subgroup G)) := by
              rw [ihk, hst]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hfull := htele ser.len le_rfl
  have hall : (∏ j : Fin ser.len, if j.val < ser.len then Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) else 1) =
      ∏ j : Fin ser.len, Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j)) :=
    Finset.prod_congr rfl fun j _ => by simp [j.isLt]
  rw [hall, ser.sub_zero, show (⟨ser.len, Nat.lt_succ_of_le le_rfl⟩ : Fin (ser.len + 1)) = Fin.last ser.len from rfl,
    ser.sub_last, inf_top_eq, inf_bot_eq] at hfull
  have hbot : Nat.card (⊥ : Subgroup G) = 1 := by
    haveI : Unique (⊥ : Subgroup G) := ⟨⟨⟨1, rfl⟩⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
    exact Nat.card_unique
  have htop : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  have hfull' : (∏ j : Fin ser.len, Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel K j))) *
      Nat.card K * Nat.card (⊥ : Subgroup G) = Nat.card (⊤ : Subgroup G) * Nat.card (⊥ : Subgroup G) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    convert hfull <;> exact Subsingleton.elim _ _
  rw [hbot, htop, mul_one, mul_one] at hfull'
  -- `K.index * |K| = |G|`
  have hlag : K.index * Nat.card K = Nat.card G := Subgroup.index_mul_card K
  have hKpos : 0 < Nat.card K := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hKpos (hfull'.trans hlag.symm)

set_option maxHeartbeats 600000 in
/-- **Theorem 2(a) (Deterministic arbitrary-subgroup coset switching over solvable groups):**
    If `G` is a finite solvable group and `K : S → Subgroup G` is any family of subgroups,
    then `cl C_max(detCosetMAC K) = C_avg(detCosetMAC K) = R_sw(detCosetRates K)`. -/
theorem detCosetSwitching_solvable_subgroup {G S : Type*} [Group G] [Fintype G] [Group.IsSolvable G]
    [Fintype S] [Nonempty S] [DecidableEq S] (K : S → Subgroup G) :
    closure (macMaxErrorRegion (detCosetMAC K)) = switchingRegion (detCosetRates K) ∧
    macOperationalRegion (detCosetMAC K) = switchingRegion (detCosetRates K) := by
  classical
  set W := detCosetMAC K
  set c := detCosetRates K
  have hconv : macOperationalRegion W ⊆ switchingRegion c := detCosetMAC_converse K
  have hsub : closure (macMaxErrorRegion W) ⊆ macOperationalRegion W :=
    closure_macMaxErrorRegion_subset_macOperationalRegion W
  -- Suffices to show `switchingRegion c ⊆ closure (macMaxErrorRegion W)`
  suffices hach_region : switchingRegion c ⊆ closure (macMaxErrorRegion W) by
    exact ⟨Set.Subset.antisymm (hsub.trans hconv) hach_region,
      Set.Subset.antisymm hconv (hach_region.trans hsub)⟩
  -- For any `(R₁*, R₂*) ∈ switchingRegion c`, every strictly interior `(R₁, R₂)` is achievable.
  obtain ⟨ser⟩ := exists_elemAbelianSeries G
  -- Sections `σ_j : V_j → G_j` with `σ_j 1 = 1`
  let σ : ∀ j : Fin ser.len, ser.layer j → ser.sub j.castSucc :=
    fun j => quotientSection ((ser.sub j.succ).subgroupOf (ser.sub j.castSucc))
  -- Prove that for any `Q : ProbDist S` and `0 ≤ R₁, 0 ≤ R₂` with `R₁ = 0 ∨ R₁ < a(Q)` and
  -- `R₂ = 0 ∨ R₂ < H(Q)`, we have `IsMacMaxErrorAchievable W R₁ R₂`.
  have hach_strict : ∀ (Q : ProbDist S) (R₁ R₂ : ℝ),
      0 ≤ R₁ → 0 ≤ R₂ →
      (R₁ = 0 ∨ R₁ < expectedRate c Q) →
      (R₂ = 0 ∨ R₂ < shannonEntropy Q) →
      IsMacMaxErrorAchievable W R₁ R₂ := by
    intro Q R₁ R₂ hR₁0 hR₂0 hR₁ hR₂
    -- Layer rates `a_j(Q) = ∑_s Q(s) log₂ |V_j / D_{s,j}|`
    let layCard (s : S) (j : Fin ser.len) : ℕ :=
      Fintype.card ((ser.layer j) ⧸ (ser.cosetKernel (K s) j))
    let aLayer (j : Fin ser.len) (Q' : ProbDist S) : ℝ :=
      ∑ s : S, Q'.pmf s * Real.logb 2 (layCard s j : ℝ)
    have hsum_aLayer : ∀ Q' : ProbDist S, ∑ j : Fin ser.len, aLayer j Q' = expectedRate c Q' := by
      intro Q'
      unfold aLayer expectedRate c detCosetRates
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hpos : ∀ j : Fin ser.len, (layCard s j : ℝ) ≠ 0 := fun j =>
        Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
      rw [← Real.logb_prod Finset.univ (fun j => (layCard s j : ℝ)) (fun j _ => hpos j)]
      congr 1
      exact_mod_cast ser.coset_index_telescope (K s)
    -- Choose active layers `J_+ = { j | 0 < aLayer j Q }` and slacks `δ_j`
    let Jpos : Finset (Fin ser.len) := Finset.univ.filter (fun j => 0 < aLayer j Q)
    have hsum_Jpos : ∑ j ∈ Jpos, aLayer j Q = expectedRate c Q := by
      rw [← hsum_aLayer Q]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Jpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      have hnn : 0 ≤ aLayer j Q := Finset.sum_nonneg fun s _ =>
        mul_nonneg (Q.nonneg s) (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos))
      linarith
    -- Define `δ_j` (positive on `Jpos`) and `k_j(n)`
    set Δ := if R₁ = 0 then (1 : ℝ) else expectedRate c Q - R₁
    have hΔ_pos : 0 < Δ := by
      dsimp only [Δ]; split_ifs with h0
      · norm_num
      · rcases hR₁ with h | hlt
        · exact (h0 h).elim
        · linarith
    let δj (j : Fin ser.len) : ℝ := min (aLayer j Q / 2) (Δ / (2 * max 1 (Jpos.card : ℝ)))
    have hδj_pos : ∀ j ∈ Jpos, 0 < δj j := fun j hj => by
      have ha : 0 < aLayer j Q := (Finset.mem_filter.mp hj).2
      exact lt_min (half_pos ha) (div_pos hΔ_pos (by positivity))
    -- Uniform type approximation tolerance `δ_type > 0` so `|aLayer j Qn - aLayer j Q| < δj j / 4` on `Jpos`
    let logG : ℝ := max 1 (Real.logb 2 (Fintype.card G : ℝ))
    have hlogG_pos : 0 < logG := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlayCard_le : ∀ s j, Real.logb 2 (layCard s j : ℝ) ≤ logG := by
      intro s j
      refine le_trans ?_ (le_max_right 1 _)
      have hle : layCard s j ≤ Fintype.card G := by
        have h1 : layCard s j ≤ (K s).index := by
          rw [← ser.coset_index_telescope (K s)]
          have hpos : ∀ i : Fin ser.len, 1 ≤ layCard s i := fun i => Fintype.card_pos
          have hprod_ge : layCard s j * 1 ≤ ∏ i : Fin ser.len, layCard s i := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
            exact Nat.mul_le_mul_left _ (Finset.one_le_prod' fun i _ => hpos i)
          simpa using hprod_ge
        exact h1.trans (by
          have hlag := Subgroup.index_mul_card (K s)
          have hKpos : 1 ≤ Nat.card (K s) := Nat.card_pos
          have : (K s).index * 1 ≤ Nat.card G := by
            rw [← hlag]; exact Nat.mul_le_mul_left _ hKpos
          simpa [Nat.card_eq_fintype_card] using this)
      exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hle)
    let δmin : ℝ := if h : Jpos.Nonempty then Jpos.inf' h δj else 1
    have hδmin_pos : 0 < δmin := by
      dsimp only [δmin]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr hδj_pos
      · norm_num
    set δtype := δmin / (4 * (Fintype.card S : ℝ) * logG)
    have hδtype_pos : 0 < δtype := div_pos hδmin_pos (by
      have hS : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      positivity)
    obtain ⟨N_type, hN_type⟩ := eventually_typeClass_approx_and_size Q hδtype_pos hR₂0 hR₂
    -- Choose blocklength threshold `N_rate` so user-1 message count ≥ 2^(n R₁) and failure prob ≤ ε'/2
    refine ⟨hR₁0, hR₂0, fun ε hε => ?_⟩
    set ε' := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_lt1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    -- Pick `N_err` so `|Jpos| * 2^(-n * δmin / 4) ≤ ε' / 2` and `N_u1` so `|G|⁻¹ * 2^(n * (R₁ + Δ/2)) ≥ 2^(n R₁)`
    obtain ⟨N_err, hN_err⟩ := exists_nat_gt
      ((4 / δmin) * max 0 (Real.logb 2 (2 * max 1 (Jpos.card : ℝ) / ε')))
    obtain ⟨N_u1, hN_u1⟩ := exists_nat_gt (2 * Real.logb 2 (Fintype.card G : ℝ) / Δ)
    refine ⟨max (max N_type 1) (max N_err N_u1), fun n hn => ?_⟩
    dsimp only
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    have hn_type : N_type ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_err : N_err ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_u1 : N_u1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    obtain ⟨Qn, hQn_mem, hQn_approx, hT_ne, hT_size⟩ := hN_type n hn_pos hn_type
    set T := typeClass hn_pos Qn
    -- For each layer `j`, set `k j := if R₁ = 0 ∨ j ∉ Jpos then 0 else ⌊n * (aLayer j Q - δj j / 2) / log₂ p_j⌋`
    let kj (j : Fin ser.len) : ℕ :=
      if R₁ = 0 ∨ j ∉ Jpos then 0
      else Nat.floor ((n : ℝ) * (aLayer j Q - δj j / 2) / Real.logb 2 (ser.prime j : ℝ))
    -- Ensemble of random linear encoders `B : ∀ j : Fin ser.len, Fin n → Fin (kj j) → Additive (ser.layer j)`
    letI (j : Fin ser.len) : Fact (Nat.Prime (ser.prime j)) := ⟨ser.hp j⟩
    letI (j : Fin ser.len) : Module (ZMod (ser.prime j)) (Additive (ser.layer j)) :=
      zmodModuleOfExpPrime (ser.prime j) (ser.layer_exp j)
    let Ω := ∀ (j : Fin ser.len), Fin n → Fin (kj j) → Additive (ser.layer j)
    -- Message space for user 1: `U := ∀ j : Fin ser.len, Fin (kj j) → ZMod (ser.prime j)`
    let U := ∀ (j : Fin ser.len), Fin (kj j) → ZMod (ser.prime j)
    -- Encoding map for `B : Ω` and `u : U` at time `t : Fin n`:
    let encCoord (B : Ω) (u : U) (t : Fin n) (j : Fin ser.len) : ser.layer j :=
      Additive.toMul (∑ i : Fin (kj j), u j i • B j t i)
    let encU (B : Ω) (u : U) (t : Fin n) : G :=
      seriesAssemble ser.sub σ (encCoord B u t)
    -- Bad event `Bad(B, s^n)`: some layer `j` has a nonzero `v : Fin (kj j) → ZMod (ser.prime j)`
    -- such that `∀ t, encCoord B v t j ∈ ser.cosetKernel (K (s^n t)) j`!
    let Bad (B : Ω) (s_seq : Fin n → S) : Prop :=
      ∃ (j : Fin ser.len) (v : Fin (kj j) → ZMod (ser.prime j)), v ≠ 0 ∧
        ∀ t : Fin n, Additive.toMul (∑ i : Fin (kj j), v i • B j t i) ∈
          ser.cosetKernel (K (s_seq t)) j
    let β (B : Ω) (s_seq : Fin n → S) : ℝ := if Bad B s_seq then 1 else 0
    -- Bound average of `β B s_seq` over `B : Ω` for every `s_seq ∈ T`:
    have havg : ∀ s_seq ∈ T, (∑ B : Ω, β B s_seq) ≤ (Fintype.card Ω : ℝ) * (ε' / 2) := by
      intro s_seq hs_seq
      -- Union bound over `j : Fin ser.len` and `v ≠ 0`
      have hbad_le : (∑ B : Ω, β B s_seq) ≤
          ∑ j : Fin ser.len, ∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
            ((Finset.univ.filter (fun B : Ω =>
              ∀ t : Fin n, Additive.toMul (∑ i : Fin (kj j), v i • B j t i) ∈
                ser.cosetKernel (K (s_seq t)) j)).card : ℝ) := by
        have h1 : (∑ B : Ω, β B s_seq) = ((Finset.univ.filter (fun B : Ω => Bad B s_seq)).card : ℝ) := by
          simp [β, Finset.sum_ite]
        rw [h1]
        have hsub_u : Finset.univ.filter (fun B : Ω => Bad B s_seq) ⊆
            (Finset.univ : Finset (Fin ser.len)).biUnion fun j =>
              ((Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0)).biUnion fun v =>
                Finset.univ.filter (fun B : Ω =>
                  ∀ t : Fin n, Additive.toMul (∑ i : Fin (kj j), v i • B j t i) ∈
                    ser.cosetKernel (K (s_seq t)) j) := by
          intro B hB
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at hB
          obtain ⟨j, v, hv, hall⟩ := hB
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩⟩
        have hnat := (Finset.card_le_card hsub_u).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
        exact_mod_cast hnat
      -- For fixed `j` and `v ≠ 0`, compute the exact fraction of `B : Ω` landing in `D_{s_t, j}` for all `t`:
      have hsingle : ∀ (j : Fin ser.len) (v : Fin (kj j) → ZMod (ser.prime j)), v ≠ 0 →
          ((Finset.univ.filter (fun B : Ω =>
            ∀ t : Fin n, Additive.toMul (∑ i : Fin (kj j), v i • B j t i) ∈
              ser.cosetKernel (K (s_seq t)) j)).card : ℝ) *
          (∏ t : Fin n, (layCard (s_seq t) j : ℝ)) = (Fintype.card Ω : ℝ) := by
        intro j v hv
        -- Split `Ω` into layer `j` (`Fin n → Fin (kj j) → Additive (ser.layer j)`) and all other layers `j' ≠ j`.
        let splitΩ : Ω ≃ (Fin n → Fin (kj j) → Additive (ser.layer j)) ×
            (∀ j' : { j' : Fin ser.len // j' ≠ j }, Fin n → Fin (kj j'.1) → Additive (ser.layer j'.1)) :=
          { toFun := fun B => (B j, fun j' => B j'.1)
            invFun := fun p j' => if h : j' = j then h ▸ p.1 else p.2 ⟨j', h⟩
            left_inv := fun B => by
              funext j'; dsimp only
              split_ifs with h
              · subst h; rfl
              · rfl
            right_inv := fun ⟨a, b⟩ =>
              Prod.ext (by simp) (funext fun j' => by simp [j'.2]) }
        have hcard_Ω : (Fintype.card Ω : ℝ) =
            (∏ _t : Fin n, (Fintype.card (Fin (kj j) → Additive (ser.layer j)) : ℝ)) *
            (Fintype.card (∀ j' : { j' : Fin ser.len // j' ≠ j },
              Fin n → Fin (kj j'.1) → Additive (ser.layer j'.1)) : ℝ) := by
          have hc := Fintype.card_congr splitΩ
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hc' : (Fintype.card Ω : ℝ) =
              ((Fintype.card (Fin (kj j) → Additive (ser.layer j)) ^ n *
                Fintype.card (∀ j' : { j' : Fin ser.len // j' ≠ j },
                  Fin n → Fin (kj j'.1) → Additive (ser.layer j'.1)) : ℕ) : ℝ) := by exact_mod_cast hc
          simpa using hc'
        -- Count over `splitΩ`: the condition only depends on `p.1` (and factors across `t : Fin n`)
        have hfilt_card : (Finset.univ.filter (fun B : Ω =>
            ∀ t : Fin n, Additive.toMul (∑ i : Fin (kj j), v i • B j t i) ∈
              ser.cosetKernel (K (s_seq t)) j)).card =
            (∏ t : Fin n, (Finset.univ.filter (fun b : Fin (kj j) → Additive (ser.layer j) =>
              Additive.toMul (∑ i : Fin (kj j), v i • b i) ∈ ser.cosetKernel (K (s_seq t)) j)).card) *
            Fintype.card (∀ j' : { j' : Fin ser.len // j' ≠ j },
              Fin n → Fin (kj j'.1) → Additive (ser.layer j'.1)) := by
          have hbij : Fintype.card (Finset.univ.filter (fun B : Ω =>
              ∀ t : Fin n, Additive.toMul (∑ i : Fin (kj j), v i • B j t i) ∈
                ser.cosetKernel (K (s_seq t)) j)) =
              Fintype.card ((∀ t : Fin n, Finset.univ.filter (fun b : Fin (kj j) → Additive (ser.layer j) =>
                Additive.toMul (∑ i : Fin (kj j), v i • b i) ∈ ser.cosetKernel (K (s_seq t)) j)) ×
              (∀ j' : { j' : Fin ser.len // j' ≠ j },
                Fin n → Fin (kj j'.1) → Additive (ser.layer j'.1))) := by
            refine Fintype.card_congr
              { toFun := fun ⟨B, hB⟩ =>
                  (fun t => ⟨B j t, by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
                    exact hB t⟩,
                   fun j' => B j'.1)
                invFun := fun ⟨f, rest⟩ =>
                  ⟨splitΩ.symm (fun t => (f t).1, rest), by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitΩ,
                      Equiv.coe_fn_symm_mk, ↓reduceDIte]
                    intro t
                    exact (Finset.mem_filter.mp (f t).2).2⟩
                left_inv := fun ⟨B, _⟩ => by
                  apply Subtype.ext; funext j'
                  simp only [splitΩ, Equiv.coe_fn_symm_mk]
                  split_ifs with h
                  · subst h; rfl
                  · rfl
                right_inv := fun ⟨f, rest⟩ => Prod.ext
                  (funext fun t => Subtype.ext (by simp [splitΩ]))
                  (funext fun ⟨j', hj'⟩ => by simp [splitΩ, hj']) }
          rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi] at hbij
          simpa only [Fintype.card_coe] using hbij
        rw [hfilt_card, Nat.cast_mul, Nat.cast_prod, hcard_Ω]
        rw [mul_right_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        -- Apply `card_linear_image_hit` with `L = QuotientGroup.mk' (D_{s_t, j})`, `φ = Equiv.refl`, `n = 0`, `T = {0}`
        let D := ser.cosetKernel (K (s_seq t)) j
        haveI : D.Normal := ⟨fun n hn g => by rw [mul_comm g n, mul_inv_cancel_right]; exact hn⟩
        letI : CommGroup ((ser.layer j) ⧸ D) := QuotientGroup.Quotient.commGroup D
        have hD_exp : ∀ w : (ser.layer j) ⧸ D, w ^ (ser.prime j) = 1 := fun w => by
          induction w using QuotientGroup.induction_on with
          | H a =>
            change QuotientGroup.mk (a ^ (ser.prime j)) = 1
            rw [ser.layer_exp j a]; rfl
        letI : Module (ZMod (ser.prime j)) (Additive ((ser.layer j) ⧸ D)) :=
          zmodModuleOfExpPrime (ser.prime j) hD_exp
        let L := zmodLinearMapOfMonoidHom (ser.prime j) (ser.layer_exp j) hD_exp (QuotientGroup.mk' D)
        have hL_surj : Function.Surjective L := fun y => by
          obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective D (Additive.toMul y)
          exact ⟨Additive.ofMul a, by
            change Additive.ofMul (QuotientGroup.mk' D a) = y
            rw [ha]; rfl⟩
        have hhit := card_linear_image_hit L hL_surj (Equiv.refl _) 0 v hv ({0} : Finset _)
        simp only [Equiv.refl_apply, add_zero, Finset.mem_singleton, Finset.card_singleton,
          Nat.cast_one, one_mul, Fintype.card_coe] at hhit
        have hiff : ∀ b : Fin (kj j) → Additive (ser.layer j),
            L (∑ i : Fin (kj j), v i • b i) = 0 ↔
              Additive.toMul (∑ i : Fin (kj j), v i • b i) ∈ D := by
          intro b
          change Additive.ofMul (QuotientGroup.mk' D (Additive.toMul (∑ i : Fin (kj j), v i • b i))) =
            Additive.ofMul 1 ↔ _
          rw [EmbeddingLike.apply_eq_iff_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        simp_rw [hiff] at hhit
        simpa [layCard, D] using hhit
      -- Now evaluate `∏_t layCard (s_seq t) j = 2^(n * aLayer j Qn)` using `s_seq ∈ typeClass hn_pos Qn`
      have hprod_eq : ∀ j : Fin ser.len,
          (∏ t : Fin n, (layCard (s_seq t) j : ℝ)) = (2 : ℝ) ^ ((n : ℝ) * aLayer j Qn) := by
        intro j
        have hlog : Real.logb 2 (∏ t : Fin n, (layCard (s_seq t) j : ℝ)) = (n : ℝ) * aLayer j Qn := by
          rw [Real.logb_prod Finset.univ (fun t => (layCard (s_seq t) j : ℝ))
            (fun t _ => Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
          -- Group by `s : S` using `empiricalType hn_pos s_seq = Qn`
          have hemp : empiricalType hn_pos s_seq = Qn := (Finset.mem_filter.mp hs_seq).2
          have hsum_s : ∑ t : Fin n, Real.logb 2 (layCard (s_seq t) j : ℝ) =
              ∑ s : S, ((typeCount s_seq s : ℕ) : ℝ) * Real.logb 2 (layCard s j : ℝ) := by
            have hpart : (Finset.univ : Finset (Fin n)) =
                Finset.univ.biUnion (fun s : S => Finset.univ.filter (fun t : Fin n => s_seq t = s)) := by
              ext t; simp
            rw [hpart, Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun s _ => ?_
              have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin n => s_seq t = s),
                  Real.logb 2 (layCard (s_seq t) j : ℝ) =
                  ∑ _t ∈ Finset.univ.filter (fun t : Fin n => s_seq t = s),
                    Real.logb 2 (layCard s j : ℝ) :=
                Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul]
              congr 2
              unfold typeCount
              congr 1
              ext t; simp
            · intro s₁ _ s₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro t ht₁ ht₂
              exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
          rw [hsum_s]
          unfold aLayer
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hQn_s : Qn.pmf s = (typeCount s_seq s : ℝ) / (n : ℝ) := by
            rw [← hemp]; rfl
          rw [hQn_s, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]
        have hpos : (0 : ℝ) < ∏ t : Fin n, (layCard (s_seq t) j : ℝ) :=
          Finset.prod_pos fun t _ => Nat.cast_pos.mpr Fintype.card_pos
        rw [← hlog, Real.rpow_logb (by norm_num) (by norm_num) hpos]
      -- Combine into `∑_B β B s_seq ≤ |Ω| * ∑_{j ∈ Jpos} 2^(-n * δmin / 4) ≤ |Ω| * (ε / 2)`
      have hterm_le : ∀ j : Fin ser.len,
          ∑ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
            ((Finset.univ.filter (fun B : Ω =>
              ∀ t : Fin n, Additive.toMul (∑ i : Fin (kj j), v i • B j t i) ∈
                ser.cosetKernel (K (s_seq t)) j)).card : ℝ) ≤
          if j ∈ Jpos then (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δmin / 4)) else 0 := by
        intro j
        by_cases hj : R₁ = 0 ∨ j ∉ Jpos
        · -- `kj j = 0`, so there are no nonzero `v : Fin 0 → ZMod p_j`!
          have hkj0 : kj j = 0 := by simp [kj, hj]
          have hemp : (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0) = ∅ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_not]
            funext i; exact (Nat.not_lt_zero i.val (hkj0 ▸ i.isLt)).elim
          rw [hemp, Finset.sum_empty]
          split_ifs <;> positivity
        · push Not at hj
          obtain ⟨hR₁_ne, hj_pos⟩ := hj
          simp only [hj_pos, ↓reduceIte]
          have hprod_pos : (0 : ℝ) < ∏ t : Fin n, (layCard (s_seq t) j : ℝ) :=
            Finset.prod_pos fun t _ => Nat.cast_pos.mpr Fintype.card_pos
          have heach : ∀ v ∈ (Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0),
              ((Finset.univ.filter (fun B : Ω =>
                ∀ t : Fin n, Additive.toMul (∑ i : Fin (kj j), v i • B j t i) ∈
                  ser.cosetKernel (K (s_seq t)) j)).card : ℝ) =
              (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * aLayer j Qn)) := by
            intro v hv
            have h1 := hsingle j v (Finset.mem_filter.mp hv).2
            rw [hprod_eq j] at h1
            rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, eq_div_iff (by positivity)]
            exact h1
          rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
          have hcard_v : (((Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0)).card : ℝ) ≤
              ((ser.prime j : ℝ) ^ (kj j)) := by
            have hnat : ((Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0)).card ≤
                (ser.prime j) ^ (kj j) := by
              calc _ ≤ Fintype.card (Fin (kj j) → ZMod (ser.prime j)) := Finset.card_le_univ _
                _ = (ser.prime j) ^ (kj j) := by simp [ZMod.card]
            exact_mod_cast hnat
          -- `(p_j)^(k_j) ≤ 2^(n * (aLayer j Q - δj j / 2))`
          have hp_gt1 : (1 : ℝ) < (ser.prime j : ℝ) := by exact_mod_cast (ser.hp j).one_lt
          have hlogp_pos : 0 < Real.logb 2 (ser.prime j : ℝ) := Real.logb_pos one_lt_two hp_gt1
          have hkj_le : (kj j : ℝ) * Real.logb 2 (ser.prime j : ℝ) ≤ (n : ℝ) * (aLayer j Q - δj j / 2) := by
            have hnot : ¬ (R₁ = 0 ∨ j ∉ Jpos) := by push Not; exact ⟨hR₁_ne, hj_pos⟩
            have hfl : (kj j : ℝ) ≤ (n : ℝ) * (aLayer j Q - δj j / 2) / Real.logb 2 (ser.prime j : ℝ) := by
              simp only [kj, hnot, ↓reduceIte]
              have hha : 0 ≤ aLayer j Q - δj j / 2 := by
                have h1 : δj j ≤ aLayer j Q / 2 := min_le_left _ _
                have h2 : 0 < aLayer j Q := (Finset.mem_filter.mp hj_pos).2
                linarith
              exact Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hha) hlogp_pos.le)
            exact (le_div_iff₀ hlogp_pos).mp hfl
          have hp_pow : (ser.prime j : ℝ) ^ (kj j) ≤ (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) := by
            have h1 : (ser.prime j : ℝ) ^ (kj j) = (2 : ℝ) ^ ((kj j : ℝ) * Real.logb 2 (ser.prime j : ℝ)) := by
              rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
            rw [h1]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hkj_le
          -- `|aLayer j Qn - aLayer j Q| < δmin / 4 ≤ δj j / 4`
          have ha_diff : aLayer j Q - δj j / 4 ≤ aLayer j Qn := by
            have hdiff : |aLayer j Qn - aLayer j Q| ≤ (Fintype.card S : ℝ) * δtype * logG := by
              have hsub_eq : aLayer j Qn - aLayer j Q =
                  ∑ s : S, (Qn.pmf s - Q.pmf s) * Real.logb 2 (layCard s j : ℝ) := by
                unfold aLayer; rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun s _ => by ring
              rw [hsub_eq]
              calc |∑ s : S, (Qn.pmf s - Q.pmf s) * Real.logb 2 (layCard s j : ℝ)|
                  ≤ ∑ s : S, |(Qn.pmf s - Q.pmf s) * Real.logb 2 (layCard s j : ℝ)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _s : S, δtype * logG := by
                    refine Finset.sum_le_sum fun s _ => ?_
                    rw [abs_mul, abs_of_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos))]
                    exact mul_le_mul (hQn_approx s).le (hlayCard_le s j)
                      (Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)) hδtype_pos.le
                _ = (Fintype.card S : ℝ) * δtype * logG := by simp [mul_assoc]
            have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            have hcancel : (Fintype.card S : ℝ) * δtype * logG = δmin / 4 := by
              dsimp only [δtype]; field_simp [hS_pos.ne', hlogG_pos.ne']
            have hδmin_le : δmin ≤ δj j := by
              have hne : Jpos.Nonempty := ⟨j, hj_pos⟩
              simp only [δmin, hne, ↓reduceDIte]
              exact Finset.inf'_le δj hj_pos
            have := (abs_le.mp (hcancel ▸ hdiff)).1
            linarith
          have hδmin_le : δmin ≤ δj j := by
            have hne : Jpos.Nonempty := ⟨j, hj_pos⟩
            simp only [δmin, hne, ↓reduceDIte]
            exact Finset.inf'_le δj hj_pos
          calc (((Finset.univ : Finset (Fin (kj j) → ZMod (ser.prime j))).filter (· ≠ 0)).card : ℝ) *
                ((Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * aLayer j Qn)))
              ≤ (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) *
                ((Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * aLayer j Qn))) :=
                mul_le_mul_of_nonneg_right (hcard_v.trans hp_pow) (by positivity)
            _ = (Fintype.card Ω : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2 - aLayer j Qn)) := by
                rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 2; ring
            _ ≤ (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δmin / 4)) := by
                refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
                  (Nat.cast_nonneg _)
                nlinarith [Nat.cast_nonneg (α := ℝ) n]
      refine hbad_le.trans ((Finset.sum_le_sum fun j _ => hterm_le j).trans ?_)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      -- `|Jpos| * 2^(-n * δmin / 4) ≤ ε' / 2`
      have hJ_le : (Jpos.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δmin / 4)) ≤ ε' / 2 := by
        have hn_gt : (4 / δmin) * max 0 (Real.logb 2 (2 * max 1 (Jpos.card : ℝ) / ε')) < (n : ℝ) :=
          lt_of_lt_of_le hN_err (by exact_mod_cast hn_err)
        have hlog_le : Real.logb 2 (2 * max 1 (Jpos.card : ℝ) / ε') ≤ (n : ℝ) * δmin / 4 := by
          have h1 := mul_lt_mul_of_pos_left hn_gt (div_pos hδmin_pos (by norm_num : (0 : ℝ) < 4))
          have h2 : δmin / 4 * (4 / δmin * max 0 (Real.logb 2 (2 * max 1 (Jpos.card : ℝ) / ε'))) =
              max 0 (Real.logb 2 (2 * max 1 (Jpos.card : ℝ) / ε')) := by
            field_simp [hδmin_pos.ne']
          rw [h2] at h1
          have h3 : max 0 (Real.logb 2 (2 * max 1 (Jpos.card : ℝ) / ε')) ≤ (n : ℝ) * δmin / 4 := by linarith
          exact le_trans (le_max_right _ _) h3
        have h2pow : 2 * max 1 (Jpos.card : ℝ) / ε' ≤ (2 : ℝ) ^ ((n : ℝ) * δmin / 4) := by
          have hpos : 0 < 2 * max 1 (Jpos.card : ℝ) / ε' := by positivity
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
          rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos] at this
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have h1 : (Jpos.card : ℝ) ≤ max 1 (Jpos.card : ℝ) := le_max_right _ _
        have h2 := (div_le_iff₀ hε'_pos).mp h2pow
        nlinarith
      calc ((Finset.univ.filter (fun j => j ∈ Jpos)).card : ℝ) *
            ((Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δmin / 4)))
          = (Fintype.card Ω : ℝ) * ((Jpos.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * δmin / 4))) := by
            have : (Finset.univ.filter (fun j => j ∈ Jpos)).card = Jpos.card := by simp
            rw [this]; ring
        _ ≤ (Fintype.card Ω : ℝ) * (ε' / 2) :=
            mul_le_mul_of_nonneg_left hJ_le (Nat.cast_nonneg _)
    -- Controller-only Markov expurgation gives a deterministic `B : Ω` with `2 * |A| ≥ |T|`!
    have hβ_nn : ∀ B s_seq, 0 ≤ β B s_seq := fun B s_seq => by dsimp only [β]; split_ifs <;> norm_num
    obtain ⟨B, hB_card⟩ := controller_markov_expurgation T β hβ_nn hε'_pos le_rfl havg
    set A := T.filter (fun s_seq => β B s_seq ≤ ε')
    -- Every `s_seq ∈ A` has `¬ Bad B s_seq` (since `ε' < 1`)
    have hA_good : ∀ s_seq ∈ A, ¬ Bad B s_seq := by
      intro s_seq hs_seq hbad
      have hle : β B s_seq ≤ ε' := (Finset.mem_filter.mp hs_seq).2
      simp only [β, hbad, ↓reduceIte] at hle
      linarith
    -- Check message set sizes: `M₁ ≤ Fintype.card U` and `M₂ ≤ A.card`
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    have hM₂_le_A : M₂ ≤ A.card := by
      rcases hT_size with rfl | h2M
      · have hM₂1 : M₂ = 1 := by simp [M₂]
        rw [hM₂1]
        have hT1 : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
        omega
      · omega
    have hM₁_le_U : M₁ ≤ Fintype.card U := by
      have hU_card : Fintype.card U = ∏ j : Fin ser.len, (ser.prime j) ^ (kj j) := by
        simp [U, Fintype.card_pi, ZMod.card]
      rw [hU_card]
      by_cases hR₁0' : R₁ = 0
      · have hM₁1 : M₁ = 1 := by simp [M₁, hR₁0']
        rw [hM₁1]
        exact Finset.one_le_prod' fun j _ => Nat.one_le_pow _ _ (ser.hp j).pos
      · refine max_le (Finset.one_le_prod' fun j _ => Nat.one_le_pow _ _ (ser.hp j).pos)
          (Nat.floor_le_of_le ?_)
        -- For each `j ∈ Jpos`, `p_j^(k_j) ≥ p_j⁻¹ * 2^(n * (aLayer j Q - δj j / 2))`
        have hprod_ge : ((∏ j : Fin ser.len, (ser.prime j) ^ (kj j) : ℕ) : ℝ) ≥
            ((∏ j ∈ Jpos, (ser.prime j : ℝ))⁻¹) *
              (2 : ℝ) ^ ((n : ℝ) * (expectedRate c Q - Δ / 2)) := by
          push_cast
          have hterm : ∀ j : Fin ser.len,
              (if j ∈ Jpos then (ser.prime j : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) else 1) ≤
                (ser.prime j : ℝ) ^ (kj j) := by
            intro j
            by_cases hj : j ∈ Jpos
            · simp only [hj, ↓reduceIte]
              have hnot : ¬ (R₁ = 0 ∨ j ∉ Jpos) := by push Not; exact ⟨hR₁0', hj⟩
              have hp_gt1 : (1 : ℝ) < (ser.prime j : ℝ) := by exact_mod_cast (ser.hp j).one_lt
              have hlogp_pos : 0 < Real.logb 2 (ser.prime j : ℝ) := Real.logb_pos one_lt_two hp_gt1
              have hfl_gt : (n : ℝ) * (aLayer j Q - δj j / 2) / Real.logb 2 (ser.prime j : ℝ) - 1 < (kj j : ℝ) := by
                simp only [kj, hnot, ↓reduceIte]
                exact Nat.sub_one_lt_floor _
              have hexp : (n : ℝ) * (aLayer j Q - δj j / 2) - Real.logb 2 (ser.prime j : ℝ) ≤
                  (kj j : ℝ) * Real.logb 2 (ser.prime j : ℝ) := by
                have h1 := mul_lt_mul_of_pos_right hfl_gt hlogp_pos
                rw [sub_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at h1
                exact h1.le
              have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
              rw [Real.rpow_sub (by norm_num),
                Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
                div_eq_inv_mul] at hpow
              have hpk : (2 : ℝ) ^ ((kj j : ℝ) * Real.logb 2 (ser.prime j : ℝ)) =
                  (ser.prime j : ℝ) ^ (kj j) := by
                rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
              rwa [hpk] at hpow
            · simp only [hj, ↓reduceIte]
              exact one_le_pow₀ (by exact_mod_cast (ser.hp j).one_lt.le)
          have hprod1 : (∏ j : Fin ser.len,
                if j ∈ Jpos then (ser.prime j : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) else 1) ≤
              ∏ j : Fin ser.len, (ser.prime j : ℝ) ^ (kj j) := by
            have hgen : ∀ s : Finset (Fin ser.len),
                (∏ j ∈ s, if j ∈ Jpos then (ser.prime j : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (aLayer j Q - δj j / 2)) else 1) ≤
                ∏ j ∈ s, (ser.prime j : ℝ) ^ (kj j) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                refine mul_le_mul (hterm a) ih ?_ (by positivity)
                exact Finset.prod_nonneg fun j _ => by split_ifs <;> positivity
            exact hgen Finset.univ
          refine le_trans ?_ hprod1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
            Finset.prod_inv_distrib, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hfilt : Finset.univ.filter (fun j : Fin ser.len => j ∈ Jpos) = Jpos := by
            ext j; simp
          rw [hfilt]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_Jpos]
          have hsum_δ : ∑ j ∈ Jpos, δj j / 2 ≤ Δ / 2 := by
            calc ∑ j ∈ Jpos, δj j / 2
                ≤ ∑ _j ∈ Jpos, (Δ / (2 * max 1 (Jpos.card : ℝ))) / 2 :=
                  Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
              _ = (Jpos.card : ℝ) * (Δ / (4 * max 1 (Jpos.card : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ Δ / 2 := by
                  have h1 : (Jpos.card : ℝ) ≤ max 1 (Jpos.card : ℝ) := le_max_right _ _
                  have hpos : (0 : ℝ) < max 1 (Jpos.card : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
                  have hdiv : (Jpos.card : ℝ) / max 1 (Jpos.card : ℝ) ≤ 1 := (div_le_one hpos).mpr h1
                  have heq : (Jpos.card : ℝ) * (Δ / (4 * max 1 (Jpos.card : ℝ))) =
                      ((Jpos.card : ℝ) / max 1 (Jpos.card : ℝ)) * (Δ / 4) := by ring
                  rw [heq]; nlinarith
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        -- Bound `∏_{j ∈ Jpos} p_j ≤ |G|`: each `j ∈ Jpos` has `aLayer j Q > 0`, hence `|ser.layer j| ≥ p_j`,
        -- and `∏_j |ser.layer j| = |G|`!
        have hprod_p_le : (∏ j ∈ Jpos, (ser.prime j : ℝ)) ≤ (Fintype.card G : ℝ) := by
          have hcard_layer : ∀ j ∈ Jpos, ser.prime j ≤ Fintype.card (ser.layer j) := by
            intro j hj
            have ha_pos : 0 < aLayer j Q := (Finset.mem_filter.mp hj).2
            have hlayer_gt1 : 1 < Fintype.card (ser.layer j) := by
              by_contra hle
              have h1 : Fintype.card (ser.layer j) ≤ 1 := by omega
              have hlay1 : ∀ s : S, layCard s j = 1 := fun s => by
                have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup (ser.cosetKernel (K s) j)
                simp only [Nat.card_eq_fintype_card] at hq
                have hpos1 : 1 ≤ layCard s j := Fintype.card_pos
                have hpos2 : 1 ≤ Fintype.card (ser.cosetKernel (K s) j) := Fintype.card_pos
                have hmul : layCard s j * Fintype.card (ser.cosetKernel (K s) j) ≤ 1 := by
                  rw [← hq]; exact h1
                nlinarith
              have ha0 : aLayer j Q = 0 := by
                unfold aLayer
                exact Finset.sum_eq_zero fun s _ => by rw [hlay1 s]; simp
              linarith
            -- `|ser.layer j| > 1` and every element has order dividing `p_j`, so `p_j ∣ |ser.layer j|`!
            have hex : ∃ x : ser.layer j, x ≠ 1 := by
              by_contra hall; push Not at hall
              have : Subsingleton (ser.layer j) := ⟨fun a b => by rw [hall a, hall b]⟩
              have := Fintype.card_le_one_iff_subsingleton.mpr this
              omega
            obtain ⟨x, hx⟩ := hex
            have hord : orderOf x = ser.prime j := by
              have hdvd : orderOf x ∣ ser.prime j := orderOf_dvd_of_pow_eq_one (ser.layer_exp j x)
              rcases (Nat.dvd_prime (ser.hp j)).mp hdvd with h1 | hp
              · exact (hx (orderOf_eq_one_iff.mp h1)).elim
              · exact hp
            have hdvd_card : ser.prime j ∣ Fintype.card (ser.layer j) := by
              rw [← hord]; exact orderOf_dvd_card
            exact Nat.le_of_dvd Fintype.card_pos hdvd_card
          have hG_eq : ∏ j : Fin ser.len, Fintype.card (ser.layer j) = Fintype.card G := by
            have hbij := seriesAssemble_bijective ser.sub ser.sub_zero ser.sub_last ser.antitone
              (fun j => ser.layerNormal j) σ (fun j v => mk_quotientSection _ v)
            have hc := Fintype.card_of_bijective hbij
            simpa [Fintype.card_pi] using hc
          have hnat : ∏ j ∈ Jpos, ser.prime j ≤ Fintype.card G := by
            calc ∏ j ∈ Jpos, ser.prime j
                ≤ ∏ j ∈ Jpos, Fintype.card (ser.layer j) :=
                  Finset.prod_le_prod' fun j hj => hcard_layer j hj
              _ ≤ ∏ j : Fin ser.len, Fintype.card (ser.layer j) :=
                  Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
                    (fun j _ _ => Fintype.card_pos)
              _ = Fintype.card G := hG_eq
          exact_mod_cast hnat
        -- Combine `|G|⁻¹ * 2^(n * (R₁ + Δ / 2)) ≥ 2^(n * R₁)`
        have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hΔ_eq : expectedRate c Q - Δ / 2 = R₁ + Δ / 2 := by
          simp only [Δ, hR₁0', ↓reduceIte]; ring
        have hinv_ge : (Fintype.card G : ℝ)⁻¹ ≤ (∏ j ∈ Jpos, (ser.prime j : ℝ))⁻¹ :=
          inv_anti₀ (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (ser.hp j).pos) hprod_p_le
        have hlogG_le : Real.logb 2 (Fintype.card G : ℝ) ≤ (n : ℝ) * (Δ / 2) := by
          have hn_gt : 2 * Real.logb 2 (Fintype.card G : ℝ) / Δ < (n : ℝ) :=
            lt_of_lt_of_le hN_u1 (by exact_mod_cast hn_u1)
          have h1 := (div_lt_iff₀ hΔ_pos).mp hn_gt
          linarith
        have hG_le_pow : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Δ / 2)) := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogG_le
          rwa [Real.rpow_logb (by norm_num) (by norm_num) hG_pos] at this
        have h1 : (2 : ℝ) ^ ((n : ℝ) * R₁) ≤
            (Fintype.card G : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (R₁ + Δ / 2)) := by
          rw [inv_mul_eq_div, le_div_iff₀ hG_pos, mul_add, Real.rpow_add (by norm_num)]
          exact mul_le_mul_of_nonneg_left hG_le_pow (by positivity)
        rw [hΔ_eq] at hprod_ge
        exact h1.trans ((mul_le_mul_of_nonneg_right hinv_ge (by positivity)).trans hprod_ge)
    -- Construct the zero-error `(n, M₁, M₂)` code on `U × A`:
    let eU : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let f₁ : Fin M₁ → Fin n → G := fun m₁ => encU B (eU (Fin.castLE hM₁_le_U m₁))
    let f₂ : Fin M₂ → Fin n → S := fun m₂ => (eA (Fin.castLE hM₂_le_A m₂)).1
    -- Injectivity of `(m₁, m₂) ↦ (fun t => detCosetOut K (f₁ m₁ t, f₂ m₂ t))`
    have hinj : Function.Injective (fun p : Fin M₁ × Fin M₂ =>
        fun t => detCosetOut K (f₁ p.1 t, f₂ p.2 t)) := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
      have hs_eq : f₂ a₂ = f₂ b₂ := funext fun t => by
        have := congrArg Sigma.fst (congrFun heq t)
        simpa [detCosetOut] using this
      have ha2 : a₂ = b₂ := Fin.castLE_injective hM₂_le_A (eA.injective (Subtype.ext hs_eq))
      subst ha2
      set s_seq := f₂ a₂
      have hs_good : ¬ Bad B s_seq := hA_good s_seq (eA (Fin.castLE hM₂_le_A a₂)).2
      set u := eU (Fin.castLE hM₁_le_U a₁)
      set u' := eU (Fin.castLE hM₁_le_U b₁)
      -- By induction on `k ≤ ser.len`, show `∀ j < k, u j = u' j`!
      have hu_eq : ∀ k : ℕ, (hk : k ≤ ser.len) → ∀ j : Fin ser.len, j.val < k → u j = u' j := by
        intro k
        induction k with
        | zero => intro _ j hj; exact (Nat.not_lt_zero _ hj).elim
        | succ k ih =>
          intro hk
          have hprev := ih (Nat.le_of_succ_le hk)
          let j₀ : Fin ser.len := ⟨k, hk⟩
          -- For every `t : Fin n`, `seriesPrefix` agrees up to `k`, so the suffixes lie in the same `K (s_seq t)`-coset!
          have hpref_eq : ∀ t : Fin n,
              seriesPrefix ser.sub σ (encCoord B u t) k =
              seriesPrefix ser.sub σ (encCoord B u' t) k := by
            intro t
            unfold seriesPrefix
            have hcongr : ∀ j ∈ (List.finRange ser.len).take k,
                (σ j (encCoord B u t j)).1 = (σ j (encCoord B u' t j)).1 := by
              intro j hj
              rw [List.mem_iff_getElem] at hj
              obtain ⟨m, hm, hmj⟩ := hj
              have hmlt : m < k := by
                rw [List.length_take] at hm
                exact lt_of_lt_of_le hm (Nat.min_le_left _ _)
              have hjv : j.val = m := by
                rw [← hmj]; simp
              have hu_j : u j = u' j := hprev j (by omega)
              simp [encCoord, hu_j]
            generalize ((List.finRange ser.len).take k) = L at hcongr ⊢
            induction L with
            | nil => rfl
            | cons a l ihl =>
              simp only [List.foldr_cons]
              rw [hcongr a List.mem_cons_self, ihl fun j hj => hcongr j (List.mem_cons_of_mem _ hj)]
          -- Left-coset intersection (eq. (5)): `encCoord B u t j₀⁻¹ * encCoord B u' t j₀ ∈ D_{s_t, j₀}`
          have hdiff_in_D : ∀ t : Fin n,
              Additive.toMul (∑ i : Fin (kj j₀), (u' j₀ i - u j₀ i) • B j₀ t i) ∈
                ser.cosetKernel (K (s_seq t)) j₀ := by
            intro t
            have hcoset : (QuotientGroup.mk (encU B u t) : G ⧸ K (s_seq t)) =
                QuotientGroup.mk (encU B u' t) := by
              have h1 := congrFun heq t
              simp only [detCosetOut, Sigma.mk.injEq, heq_eq_eq, true_and] at h1
              exact h1
            rw [QuotientGroup.eq] at hcoset
            -- `(encU B u t)⁻¹ * (encU B u' t) ∈ K (s_seq t)`
            dsimp only [encU] at hcoset
            rw [seriesAssemble_eq_prefix_mul_suffix ser.sub σ (encCoord B u t) k,
              seriesAssemble_eq_prefix_mul_suffix ser.sub σ (encCoord B u' t) k,
              hpref_eq t] at hcoset
            have hcancel : (seriesPrefix ser.sub σ (encCoord B u' t) k *
                seriesSuffix ser.sub σ (encCoord B u t) k)⁻¹ *
                (seriesPrefix ser.sub σ (encCoord B u' t) k *
                seriesSuffix ser.sub σ (encCoord B u' t) k) =
                (seriesSuffix ser.sub σ (encCoord B u t) k)⁻¹ *
                seriesSuffix ser.sub σ (encCoord B u' t) k := by group
            rw [hcancel] at hcoset
            have hsuf_u : seriesSuffix ser.sub σ (encCoord B u t) k ∈ ser.sub j₀.castSucc :=
              seriesSuffix_mem ser.sub ser.antitone σ (encCoord B u t) j₀.castSucc
            have hsuf_u' : seriesSuffix ser.sub σ (encCoord B u' t) k ∈ ser.sub j₀.castSucc :=
              seriesSuffix_mem ser.sub ser.antitone σ (encCoord B u' t) j₀.castSucc
            have hmem_G : (seriesSuffix ser.sub σ (encCoord B u t) k)⁻¹ *
                seriesSuffix ser.sub σ (encCoord B u' t) k ∈ ser.sub j₀.castSucc :=
              (ser.sub j₀.castSucc).mul_mem ((ser.sub j₀.castSucc).inv_mem hsuf_u) hsuf_u'
            -- Project to `ser.layer j₀`: `mk (suf_u⁻¹ * suf_u') = (encCoord B u t j₀)⁻¹ * (encCoord B u' t j₀)`
            have hmk_suf : ∀ (c : ∀ j : Fin ser.len, ser.layer j),
                (QuotientGroup.mk ⟨seriesSuffix ser.sub σ c k,
                  seriesSuffix_mem ser.sub ser.antitone σ c j₀.castSucc⟩ : ser.layer j₀) = c j₀ := by
              intro c
              have hstep := seriesSuffix_step ser.sub σ c j₀
              have htail : seriesSuffix ser.sub σ c (k + 1) ∈ ser.sub j₀.succ :=
                seriesSuffix_mem ser.sub ser.antitone σ c j₀.succ
              rw [← mk_quotientSection ((ser.sub j₀.succ).subgroupOf (ser.sub j₀.castSucc)) (c j₀),
                QuotientGroup.eq]
              show ((⟨seriesSuffix ser.sub σ c k, _⟩ : ser.sub j₀.castSucc)⁻¹ * σ j₀ (c j₀) :
                ser.sub j₀.castSucc).1 ∈ ser.sub j₀.succ
              have hcalc : (seriesSuffix ser.sub σ c k)⁻¹ * (σ j₀ (c j₀)).1 =
                  (seriesSuffix ser.sub σ c (k + 1))⁻¹ := by
                change seriesSuffix ser.sub σ c k =
                  (σ j₀ (c j₀)).1 * seriesSuffix ser.sub σ c (k + 1) at hstep
                rw [hstep]; group
              change (seriesSuffix ser.sub σ c k)⁻¹ * (σ j₀ (c j₀)).1 ∈ ser.sub j₀.succ
              rw [hcalc]
              exact (ser.sub j₀.succ).inv_mem htail
            have hmk_prod : (QuotientGroup.mk ⟨(seriesSuffix ser.sub σ (encCoord B u t) k)⁻¹ *
                seriesSuffix ser.sub σ (encCoord B u' t) k, hmem_G⟩ : ser.layer j₀) =
                (encCoord B u t j₀)⁻¹ * encCoord B u' t j₀ := by
              have h1 : (⟨(seriesSuffix ser.sub σ (encCoord B u t) k)⁻¹ *
                  seriesSuffix ser.sub σ (encCoord B u' t) k, hmem_G⟩ : ser.sub j₀.castSucc) =
                  (⟨seriesSuffix ser.sub σ (encCoord B u t) k, hsuf_u⟩ : ser.sub j₀.castSucc)⁻¹ *
                  ⟨seriesSuffix ser.sub σ (encCoord B u' t) k, hsuf_u'⟩ := rfl
              rw [h1, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk_suf, hmk_suf]
            have hinD : (encCoord B u t j₀)⁻¹ * encCoord B u' t j₀ ∈
                ser.cosetKernel (K (s_seq t)) j₀ := by
              rw [← hmk_prod]
              exact ⟨⟨_, hmem_G⟩, hcoset, rfl⟩
            -- Identify `(encCoord B u t j₀)⁻¹ * encCoord B u' t j₀` with `Additive.toMul (∑ i, (u' j₀ i - u j₀ i) • B j₀ t i)`
            have hlin_eq : Additive.toMul (∑ i : Fin (kj j₀), (u' j₀ i - u j₀ i) • B j₀ t i) =
                (encCoord B u t j₀)⁻¹ * encCoord B u' t j₀ := by
              have hsub : (∑ i : Fin (kj j₀), (u' j₀ i - u j₀ i) • B j₀ t i) =
                  (∑ i : Fin (kj j₀), u' j₀ i • B j₀ t i) - (∑ i : Fin (kj j₀), u j₀ i • B j₀ t i) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
              rw [hsub, sub_eq_neg_add, toMul_add, toMul_neg]
            rwa [hlin_eq]
          -- Since `¬ Bad B s_seq`, `u' j₀ - u j₀ = 0`, so `u j₀ = u' j₀`!
          have hj₀_eq : u j₀ = u' j₀ := by
            by_contra hne
            apply hs_good
            refine ⟨j₀, fun i => u' j₀ i - u j₀ i, ?_, hdiff_in_D⟩
            intro h0
            apply hne
            funext i
            have := congrFun h0 i
            exact (sub_eq_zero.mp this).symm
          intro j hj
          by_cases hlt : j.val < k
          · exact hprev j hlt
          · have : j = j₀ := Fin.ext (by show j.val = k; omega)
            rw [this]; exact hj₀_eq
      have hu_all : u = u' := funext fun j => hu_eq ser.len le_rfl j j.isLt
      have ha1 : a₁ = b₁ := Fin.castLE_injective hM₁_le_U (eU.injective hu_all)
      rw [ha1]
    haveI : Nonempty (Fin M₁) := ⟨⟨0, max_one_floor_rpow_pos n R₁⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, max_one_floor_rpow_pos n R₂⟩⟩
    let dec : (Fin n → Σ s : S, G ⧸ K s) → Fin M₁ × Fin M₂ :=
      Function.invFun (fun p => fun t => detCosetOut K (f₁ p.1 t, f₂ p.2 t))
    refine ⟨f₁, f₂, dec, fun m₁ m₂ => ?_⟩
    have herr : macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ = 0 := by
      unfold macMsgPairError
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hy
      · have hex : ∃ t : Fin n, y t ≠ detCosetOut K (f₁ m₁ t, f₂ m₂ t) := by
          by_contra hall; push Not at hall
          apply hy
          rw [funext hall]
          exact Function.leftInverse_invFun hinj (m₁, m₂)
        obtain ⟨t₀, ht₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [W, detCosetMAC, ht₀])
      · rfl
    rw [herr]; exact hε.le
  -- Conclude `switchingRegion c ⊆ closure (macMaxErrorRegion W)`
  rintro ⟨r₁, r₂⟩ ⟨hr₁0, hr₂0, Q, hr₁Q, hr₂Q⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r₁' := if r₁ = 0 then 0 else max 0 (r₁ - ε / 2)
  let r₂' := if r₂ = 0 then 0 else max 0 (r₂ - ε / 2)
  have hr₁'_ach : r₁' = 0 ∨ r₁' < expectedRate c Q := by
    dsimp only [r₁']; split_ifs with h0
    · exact Or.inl rfl
    · right
      have hr1_pos : 0 < r₁ := lt_of_le_of_ne hr₁0 (Ne.symm h0)
      exact max_lt (by linarith) (by linarith)
  have hr₂'_ach : r₂' = 0 ∨ r₂' < shannonEntropy Q := by
    dsimp only [r₂']; split_ifs with h0
    · exact Or.inl rfl
    · right
      have hr2_pos : 0 < r₂ := lt_of_le_of_ne hr₂0 (Ne.symm h0)
      exact max_lt (by linarith) (by linarith)
  have hr₁'0 : 0 ≤ r₁' := by dsimp only [r₁']; split_ifs; exact le_rfl; exact le_max_left _ _
  have hr₂'0 : 0 ≤ r₂' := by dsimp only [r₂']; split_ifs; exact le_rfl; exact le_max_left _ _
  refine ⟨(r₁', r₂'), hach_strict Q r₁' r₂' hr₁'0 hr₂'0 hr₁'_ach hr₂'_ach, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · dsimp only [r₁']; split_ifs with h0
    · simpa [h0] using hε
    · rw [abs_lt]
      have hle : max (0 : ℝ) (r₁ - ε / 2) ≤ r₁ := max_le hr₁0 (by linarith)
      have hge : r₁ - ε / 2 ≤ max (0 : ℝ) (r₁ - ε / 2) := le_max_right _ _
      constructor <;> linarith
  · dsimp only [r₂']; split_ifs with h0
    · simpa [h0] using hε
    · rw [abs_lt]
      have hle : max (0 : ℝ) (r₂ - ε / 2) ≤ r₂ := max_le hr₂0 (by linarith)
      have hge : r₂ - ε / 2 ≤ max (0 : ℝ) (r₂ - ε / 2) := le_max_right _ _
      constructor <;> linarith

end DetCosetSolvable

end InfoTheory.PaperProofs.MacMaxErrorSwitching
