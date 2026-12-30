import InfoTheory.PaperProofs.WatermarkPackingSupport.Corollary1

/-!
# Theorem 2: Unrestricted Discrete Keys and Short Uniform Keys

Proves Theorem 2 (`thm:test`) of *Exact-Cover Watermarking With a Prescribed Key Law*:
1. `packingVal_le_testVal`: For every prescribed key law, `V(B) ≤ U(B)`.
2. `unrestricted_key_achievability`: For any `B ≥ 1` and `J ≥ 1`, there exists a finite
   key law and a `J`-message exact-cover code of error at most `1 - (1 - B⁻¹)^(J-1) U(B)`.
3. `theorem2_unrestricted_capacity`: With unrestricted discrete keys (and NO alphabet
   growth condition), the exact-cover and vanishing-TV capacities equal the threshold
   `sup {R ≥ 0 : U_n(2^{nR}) → 1}` (in `ENNReal`, and in `ℝ` whenever bounded).
4. `short_uniform_key_packing` & `theorem2_short_uniform_key`: Under `ln H_n = O(n)`,
   a uniform key of `⌈log₂(n |Y_n|)⌉` bits for `n ≥ 2` suffices to achieve the same
   capacity `sup {R ≥ 0 : U_n(2^{nR}) → 1}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace InfoTheory.PaperProofs.WatermarkPacking

/-- A watermarking problem without a prescribed key law (cover alphabet `Y`, output
alphabet `T`, strictly positive cover law `P`, nonempty channel family `𝒲`). -/
structure BaseWatermarkModel where
  Y : Type
  T : Type
  [fintypeY : Fintype Y]
  [decEqY : DecidableEq Y]
  [fintypeT : Fintype T]
  [decEqT : DecidableEq T]
  P : Y → ℝ
  P_pos : ∀ y, 0 < P y
  P_sum : ∑ y : Y, P y = 1
  𝒲 : Set (Channel Y T)
  𝒲_nonempty : 𝒲.Nonempty

attribute [instance] BaseWatermarkModel.fintypeY BaseWatermarkModel.decEqY
  BaseWatermarkModel.fintypeT BaseWatermarkModel.decEqT

namespace BaseWatermarkModel

/-- Attach a discrete key law `(K, p)` to a base watermarking model. -/
@[reducible] def withKey (BM : BaseWatermarkModel) (K : Type) [Countable K] [DecidableEq K]
    (p : K → ℝ) (p_pos : ∀ k, 0 < p k) (p_sum : HasSum p 1) : WatermarkModel where
  Y := BM.Y
  T := BM.T
  K := K
  P := BM.P
  P_pos := BM.P_pos
  P_sum := BM.P_sum
  p := p
  p_pos := p_pos
  p_sum := p_sum
  𝒲 := BM.𝒲
  𝒲_nonempty := BM.𝒲_nonempty

/-- Attach a trivial single-key law (used to access key-independent `U(B)` and `H`). -/
@[reducible] def withTrivialKey (BM : BaseWatermarkModel) : WatermarkModel :=
  BM.withKey Unit (fun _ => 1) (fun _ => zero_lt_one) (by simpa using hasSum_fintype (fun _ : Unit => (1 : ℝ)))

/-- Attach a uniform key on `Fin L` (`L > 0`). -/
@[reducible] noncomputable def withUniformKey (BM : BaseWatermarkModel) (L : ℕ) (hL : 0 < L) : WatermarkModel :=
  BM.withKey (Fin L) (fun _ => (L : ℝ)⁻¹)
    (fun _ => inv_pos.mpr (Nat.cast_pos.mpr hL))
    (by
      have hne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
      have hsum : ∑ _k : Fin L, (L : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hne]
      rw [← hsum]
      exact hasSum_fintype _)

/-- Key-independent test value `U(B)` of a base watermarking model. -/
noncomputable def U (BM : BaseWatermarkModel) (B : ℝ) : ℝ :=
  BM.withTrivialKey.U B

/-- Alphabet size parameter `H = |Y| (1 + |T|)`. -/
def alphabetH (BM : BaseWatermarkModel) : ℕ :=
  BM.withTrivialKey.alphabetH

lemma withKey_U (BM : BaseWatermarkModel) (K : Type) [Countable K] [DecidableEq K]
    (p : K → ℝ) (p_pos : ∀ k, 0 < p k) (p_sum : HasSum p 1) (B : ℝ) :
    (BM.withKey K p p_pos p_sum).U B = BM.U B := rfl

lemma withKey_alphabetH (BM : BaseWatermarkModel) (K : Type) [Countable K] [DecidableEq K]
    (p : K → ℝ) (p_pos : ∀ k, 0 < p k) (p_sum : HasSum p 1) :
    (BM.withKey K p p_pos p_sum).alphabetH = BM.alphabetH := rfl

end BaseWatermarkModel

/-! ### Part 1: Every packing induces a feasible test (`V(B) ≤ U(B)`) -/

/-- Every `B`-feasible packing induces a `B`-feasible test with identical objective,
so `V(B) ≤ U(B)` for every prescribed key law. -/
theorem packingVal_le_testVal (M : WatermarkModel) {B : ℝ} (hB : 0 < B) :
    M.V B ≤ M.U B := by
  have hne : (Set.range (fun π : M.Packing B => π.obj)).Nonempty :=
    ⟨(M.trivialPacking hB).obj, M.trivialPacking hB, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨π, rfl⟩
  -- Induced test w(y, t) = (∑'_k ∑_{S ∋ t} p_k x_{kSy}) / P(y)
  let w : M.Y → M.T → ℝ := fun y t =>
    (∑' k : M.K, ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), M.p k * π.x k S y) / M.P y
  have hsum_k : ∀ y t,
      Summable (fun k : M.K => ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S),
        M.p k * π.x k S y) := fun y t =>
    Summable.of_nonneg_of_le
      (fun k => Finset.sum_nonneg fun S _ => mul_nonneg (M.p_nonneg k) (π.x_nonneg k S y))
      (fun k => Finset.sum_le_univ_sum_of_nonneg fun S =>
        mul_nonneg (M.p_nonneg k) (π.x_nonneg k S y))
      (π.x_cover y).summable
  have hw_feas : M.IsFeasibleTest B w := by
    constructor
    · intro y t
      constructor
      · exact div_nonneg (tsum_nonneg fun k => Finset.sum_nonneg fun S _ =>
          mul_nonneg (M.p_nonneg k) (π.x_nonneg k S y)) (M.P_nonneg y)
      · rw [div_le_one (M.P_pos y), ← (π.x_cover y).tsum_eq]
        exact (hsum_k y t).tsum_le_tsum
          (fun k => Finset.sum_le_univ_sum_of_nonneg fun S =>
            mul_nonneg (M.p_nonneg k) (π.x_nonneg k S y))
          (π.x_cover y).summable
    · intro t
      have h1 : ∑ y : M.Y, M.P y * w y t =
          ∑' k : M.K, M.p k * ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), π.a k S := by
        have hpt : ∀ y : M.Y, M.P y * w y t =
            ∑' k : M.K, ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S),
              M.p k * π.x k S y := fun y => mul_div_cancel₀ _ (ne_of_gt (M.P_pos y))
        simp_rw [hpt]
        rw [← Summable.tsum_finsetSum (fun y _ => hsum_k y t)]
        congr 1; ext k
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, π.x_sum_y]
      rw [h1]
      calc (∑' k : M.K, M.p k * ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), π.a k S)
          ≤ ∑' k : M.K, M.p k * B⁻¹ := by
            refine Summable.tsum_le_tsum ?_ ?_ (M.p_summable.mul_right _)
            · intro k
              exact mul_le_mul_of_nonneg_left (π.a_budget k t) (M.p_nonneg k)
            · refine Summable.of_nonneg_of_le
                (fun k => mul_nonneg (M.p_nonneg k) (Finset.sum_nonneg fun S _ => π.a_nonneg k S))
                (fun k => mul_le_mul_of_nonneg_left (π.a_budget k t) (M.p_nonneg k))
                (M.p_summable.mul_right _)
        _ = B⁻¹ := by rw [tsum_mul_right, M.p_sum.tsum_eq, one_mul]
  -- Objective equality: testChannelObj w W = π.channelObj W
  have hobj_eq : ∀ W : Channel M.Y M.T, M.testChannelObj w W = π.channelObj W := by
    intro W
    unfold WatermarkModel.testChannelObj WatermarkModel.Packing.channelObj
    have hpt : ∀ y t, M.P y * W.prob y t * w y t =
        ∑' k : M.K, W.prob y t * ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S),
          M.p k * π.x k S y := by
      intro y t
      dsimp only [w]
      rw [mul_right_comm, mul_div_cancel₀ _ (ne_of_gt (M.P_pos y)), mul_comm _ (W.prob y t),
        ← tsum_mul_left]
    simp_rw [hpt]
    have hsum_yt : ∀ y t, Summable (fun k : M.K =>
        W.prob y t * ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), M.p k * π.x k S y) :=
      fun y t => (hsum_k y t).mul_left _
    have hinner : ∀ y : M.Y,
        (∑ t : M.T, ∑' k : M.K, W.prob y t *
          ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), M.p k * π.x k S y) =
        ∑' k : M.K, ∑ t : M.T, W.prob y t *
          ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), M.p k * π.x k S y :=
      fun y => (Summable.tsum_finsetSum (fun t _ => hsum_yt y t)).symm
    simp_rw [hinner]
    rw [← Summable.tsum_finsetSum (fun y _ => summable_sum fun t _ => hsum_yt y t)]
    congr 1; ext k
    -- Rearrange finite sums over y, t, S
    have hrew : (∑ y : M.Y, ∑ t : M.T, W.prob y t *
        ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), M.p k * π.x k S y) =
        ∑ y : M.Y, ∑ t : M.T, ∑ S : Finset M.T,
          if t ∈ S then M.p k * (π.x k S y * W.prob y t) else 0 := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    rw [hrew]
    trans ∑ y : M.Y, ∑ S : Finset M.T, ∑ t : M.T,
        if t ∈ S then M.p k * (π.x k S y * W.prob y t) else 0
    · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Channel.probSet
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hobj : π.obj = M.testObj w := by
    unfold WatermarkModel.Packing.obj WatermarkModel.testObj
    congr 1; ext v
    simp [hobj_eq]
  show π.obj ≤ M.U B
  rw [hobj]
  exact M.testObj_le_U hw_feas

/-! ### Part 2: Independent Bernoulli-subset identities -/

/-- For any `w : T → ℝ`, `∑_{S ⊆ T} (∏_{t ∈ S} w t) (∏_{t ∉ S} (1 - w t)) = 1`. -/
private lemma bernoulli_subset_sum_one {T : Type*} [Fintype T] [DecidableEq T] (w : T → ℝ) :
    ∑ S : Finset T, (∏ t ∈ S, w t) * (∏ t ∈ Sᶜ, (1 - w t)) = 1 := by
  have h := Finset.prod_add w (fun t => 1 - w t) (Finset.univ : Finset T)
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
  calc ∑ S : Finset T, (∏ t ∈ S, w t) * (∏ t ∈ Sᶜ, (1 - w t))
      = ∑ S : Finset T, (∏ t ∈ S, w t) * (∏ t ∈ Finset.univ \ S, (1 - w t)) :=
        Finset.sum_congr rfl fun S _ => by rw [Finset.compl_eq_univ_sdiff]
    _ = 1 := h.symm

/-- Inclusion probability of `t₀` under independent Bernoulli draws `w : T → ℝ` is `w t₀`. -/
private lemma bernoulli_subset_mem_sum {T : Type*} [Fintype T] [DecidableEq T]
    (w : T → ℝ) (t₀ : T) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset T => t₀ ∈ S),
      (∏ t ∈ S, w t) * (∏ t ∈ Sᶜ, (1 - w t)) = w t₀ := by
  have h := Finset.prod_add w (fun t => 1 - w t) ((Finset.univ : Finset T).erase t₀)
  have hlhs : ∏ t ∈ (Finset.univ : Finset T).erase t₀, (w t + (1 - w t)) = 1 := by
    simp
  rw [hlhs] at h
  have hbij : (∑ S ∈ Finset.univ.filter (fun S : Finset T => t₀ ∈ S),
      (∏ t ∈ S, w t) * (∏ t ∈ Sᶜ, (1 - w t))) =
      w t₀ * ∑ S' ∈ ((Finset.univ : Finset T).erase t₀).powerset,
        (∏ t ∈ S', w t) * (∏ t ∈ ((Finset.univ : Finset T).erase t₀) \ S', (1 - w t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => S.erase t₀) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      intro t ht
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, Finset.mem_univ t⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have ht₁ : t₀ ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have ht₂ : t₀ ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase ht₁, ← Finset.insert_erase ht₂, heq]
    · intro S' hS'
      have hnot : t₀ ∉ S' := fun ht => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS' ht)).1 rfl
      refine ⟨insert t₀ S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
      exact Finset.erase_insert hnot
    · intro S hS
      have ht : t₀ ∈ S := (Finset.mem_filter.mp hS).2
      have hprod1 : ∏ t ∈ S, w t = w t₀ * ∏ t ∈ S.erase t₀, w t :=
        (Finset.mul_prod_erase S w ht).symm
      have hcompl : Sᶜ = ((Finset.univ : Finset T).erase t₀) \ (S.erase t₀) := by
        ext t
        simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases hteq : t = t₀
        · subst hteq; simp [ht]
        · simp [hteq]
      rw [hprod1, hcompl]; ring
  rw [hbij, ← h, mul_one]

/-- Non-inclusion probability of `t₀` under independent Bernoulli draws is `1 - w t₀`. -/
private lemma bernoulli_subset_not_mem_sum {T : Type*} [Fintype T] [DecidableEq T]
    (w : T → ℝ) (t₀ : T) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset T => t₀ ∉ S),
      (∏ t ∈ S, w t) * (∏ t ∈ Sᶜ, (1 - w t)) = 1 - w t₀ := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset T))
    (fun S : Finset T => t₀ ∈ S) (fun S => (∏ t ∈ S, w t) * (∏ t ∈ Sᶜ, (1 - w t)))
  rw [bernoulli_subset_sum_one, bernoulli_subset_mem_sum] at hsplit
  linarith

/-! ### Part 3: Unrestricted discrete key achievability (no alphabet growth condition) -/

/-- **Unrestricted-key direct construction:** For any `B ≥ 1` and `J ≥ 1`, there exists a
finite key law and a `J`-message exact-cover code of error at most
`1 - (1 - B⁻¹)^(J - 1) U(B)`. -/
theorem unrestricted_key_achievability (BM : BaseWatermarkModel) {J : ℕ} (hJ : 0 < J)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ (K : Type) (_ : Countable K) (_ : DecidableEq K) (p : K → ℝ)
      (hp_pos : ∀ k, 0 < p k) (hp_sum : HasSum p 1)
      (C : (BM.withKey K p hp_pos hp_sum).Code J),
      C.IsExact ∧ C.HasErrorAtMost (1 - (1 - B⁻¹) ^ (J - 1) * BM.U B) := by
  classical
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  obtain ⟨w, hw_feas, hw_opt⟩ := BM.withTrivialKey.exists_optimal_test hBpos
  -- Single-pair distribution ν(y, S) = P(y) ∏_{t ∈ S} w(y,t) ∏_{t ∉ S} (1 - w(y,t))
  let ν : BM.Y × Finset BM.T → ℝ := fun p =>
    BM.P p.1 * ((∏ t ∈ p.2, w p.1 t) * (∏ t ∈ p.2ᶜ, (1 - w p.1 t)))
  have hν_nonneg : ∀ p, 0 ≤ ν p := fun ⟨y, S⟩ =>
    mul_nonneg (le_of_lt (BM.P_pos y)) (mul_nonneg
      (Finset.prod_nonneg fun t _ => (hw_feas.1 y t).1)
      (Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hw_feas.1 y t).2))
  have hν_margY : ∀ y : BM.Y, ∑ S : Finset BM.T, ν (y, S) = BM.P y := fun y => by
    dsimp only [ν]
    rw [← Finset.mul_sum, bernoulli_subset_sum_one (w y), mul_one]
  have hν_sum_one : ∑ p : BM.Y × Finset BM.T, ν p = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hν_margY]
    exact BM.P_sum
  -- Raw product distribution on K_raw = Fin J → BM.Y × Finset BM.T
  let Kraw := Fin J → BM.Y × Finset BM.T
  let praw : Kraw → ℝ := fun k => ∏ j : Fin J, ν (k j)
  have hpraw_nonneg : ∀ k, 0 ≤ praw k := fun k => Finset.prod_nonneg fun j _ => hν_nonneg (k j)
  have hpraw_sum : ∑ k : Kraw, praw k = 1 := by
    dsimp only [praw]
    rw [← Fintype.prod_sum]
    simp [hν_sum_one]
  -- Support subtype K = {k : Kraw // 0 < praw k}
  let K := {k : Kraw // 0 < praw k}
  let p : K → ℝ := fun k => praw k.1
  have hp_pos : ∀ k : K, 0 < p k := fun k => k.2
  have hp_sum : HasSum p 1 := by
    have hfin : ∑ k : K, p k = 1 := by
      have hsub : ∑ k : K, p k = ∑ k ∈ Finset.univ.filter (fun k : Kraw => 0 < praw k), praw k :=
        (Finset.sum_subtype (Finset.univ.filter (fun k : Kraw => 0 < praw k))
          (fun _ => by simp) praw).symm
      rw [hsub, ← hpraw_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hle : praw k ≤ 0 := not_lt.mp (fun h => hnot ⟨Finset.mem_univ k, h⟩)
      exact le_antisymm hle (hpraw_nonneg k)
    rw [← hfin]
    exact hasSum_fintype p
  let M : WatermarkModel := BM.withKey K p hp_pos hp_sum
  let m0 : Fin J := ⟨0, hJ⟩
  -- Unique set membership decoder (defined on Kraw so both K and Kraw can use it)
  let detDec : Kraw → BM.T → Fin J := fun k t =>
    if h : ∃ m' : Fin J, t ∈ (k m').2 ∧ ∀ m'' : Fin J, t ∈ (k m'').2 → m'' = m' then
      Classical.choose h
    else m0
  let C : M.Code J :=
    { Q := fun m k y => if (k.1 m).1 = y then 1 else 0
      Q_nonneg := fun m k y => by split_ifs <;> norm_num
      Q_sum := fun m k => by simp [Finset.sum_ite_eq]
      dec := fun k t m => if detDec k.1 t = m then 1 else 0
      dec_nonneg := fun k t m => by split_ifs <;> norm_num
      dec_sum := fun k t => le_of_eq (by simp [Finset.sum_ite_eq]) }
  -- Helper: sum over K equals sum over Kraw whenever summand is 0 when praw k = 0
  have hsumK_eq : ∀ f : Kraw → ℝ,
      (∑' k : K, p k * f k.1) = ∑ k : Kraw, praw k * f k := by
    intro f
    rw [tsum_fintype]
    have hsub : ∑ k : K, p k * f k.1 =
        ∑ k ∈ Finset.univ.filter (fun k : Kraw => 0 < praw k), praw k * f k :=
      (Finset.sum_subtype (Finset.univ.filter (fun k : Kraw => 0 < praw k))
        (fun _ => by simp) (fun k => praw k * f k)).symm
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
    rw [Finset.mem_filter] at hnot
    have hle : praw k ≤ 0 := not_lt.mp (fun h => hnot ⟨Finset.mem_univ k, h⟩)
    rw [le_antisymm hle (hpraw_nonneg k), zero_mul]
  -- Exact cover
  have hExact : C.IsExact := by
    intro m y
    unfold WatermarkModel.Code.marginal
    simp only [M, C]
    rw [hsumK_eq (fun k => if (k m).1 = y then 1 else 0)]
    have hrew : ∀ k : Kraw,
        praw k * (if (k m).1 = y then (1 : ℝ) else 0) =
        ∏ j : Fin J, (ν (k j) * if j = m then (if (k j).1 = y then (1 : ℝ) else 0) else 1) := by
      intro k
      rw [Finset.prod_mul_distrib]
      have hprod_ind : (∏ j : Fin J, if j = m then (if (k j).1 = y then (1 : ℝ) else 0) else 1) =
          if (k m).1 = y then 1 else 0 := by
        rw [Finset.prod_ite_eq']; simp
      rw [hprod_ind]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (j : Fin J) (q : BM.Y × Finset BM.T) =>
      ν q * if j = m then (if q.1 = y then (1 : ℝ) else 0) else 1)]
    have hfac : ∀ j : Fin J,
        (∑ q : BM.Y × Finset BM.T,
          ν q * if j = m then (if q.1 = y then (1 : ℝ) else 0) else 1) =
        if j = m then BM.P y else 1 := by
      intro j
      by_cases hj : j = m
      · subst hj
        simp only [↓reduceIte, Fintype.sum_prod_type]
        calc ∑ y' : BM.Y, ∑ S : Finset BM.T, ν (y', S) * (if y' = y then 1 else 0)
            = ∑ y' : BM.Y, (if y' = y then 1 else 0) * ∑ S : Finset BM.T, ν (y', S) := by
              refine Finset.sum_congr rfl fun y' _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
          _ = BM.P y := by simp [hν_margY]
      · simp only [hj, ↓reduceIte, mul_one, hν_sum_one]
    simp_rw [hfac]
    simp
  -- Error bound
  have hErr : C.HasErrorAtMost (1 - (1 - B⁻¹) ^ (J - 1) * BM.U B) := by
    intro m W hW
    simp only [sub_sub_cancel]
    unfold WatermarkModel.Code.success
    simp only [M, C]
    rw [hsumK_eq (fun k => ∑ y : BM.Y, (if (k m).1 = y then (1 : ℝ) else 0) *
      ∑ t : BM.T, W.prob y t * (if detDec k t = m then 1 else 0))]
    -- Pointwise lower bound: if t ∈ (k m).2 and ∀ j ≠ m, t ∉ (k j).2, then detDec k t = m
    have hpt : ∀ (k : Kraw) (t : BM.T),
        (if t ∈ (k m).2 then (1 : ℝ) else 0) *
          (∏ j ∈ Finset.univ.erase m, if t ∉ (k j).2 then (1 : ℝ) else 0) ≤
        if detDec k t = m then 1 else 0 := by
      intro k t
      by_cases htm : t ∈ (k m).2
      · by_cases hall : ∀ j ∈ Finset.univ.erase m, t ∉ (k j).2
        · have hex : ∃ m' : Fin J, t ∈ (k m').2 ∧ ∀ m'' : Fin J, t ∈ (k m'').2 → m'' = m' := by
            refine ⟨m, htm, fun m'' hm'' => ?_⟩
            by_contra hne
            exact hall m'' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hm''
          have hdec : detDec k t = m := by
            dsimp only [detDec]
            rw [dif_pos hex]
            exact (Classical.choose_spec hex).2 m htm |>.symm
          have hprod1 : ∏ j ∈ Finset.univ.erase m, (if t ∉ (k j).2 then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun j hj => by rw [if_pos (hall j hj)]
          rw [if_pos htm, hprod1, if_pos hdec, mul_one]
        · push Not at hall
          rcases hall with ⟨j, hj, htj⟩
          have hprod0 : ∏ j' ∈ Finset.univ.erase m, (if t ∉ (k j').2 then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero hj (by rw [if_neg (not_not.mpr htj)])
          rw [hprod0, mul_zero]; split_ifs <;> norm_num
      · rw [if_neg htm, zero_mul]; split_ifs <;> norm_num
    have hge1 :
        ∑ t : BM.T, ∑ k : Kraw, praw k *
          (W.prob (k m).1 t * (if t ∈ (k m).2 then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase m, if t ∉ (k j).2 then (1 : ℝ) else 0) ≤
        ∑ k : Kraw, praw k * ∑ y : BM.Y, (if (k m).1 = y then (1 : ℝ) else 0) *
          ∑ t : BM.T, W.prob y t * (if detDec k t = m then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hpraw_nonneg k)
      have hsimpY : (∑ y : BM.Y, (if (k m).1 = y then (1 : ℝ) else 0) *
          ∑ t : BM.T, W.prob y t * (if detDec k t = m then 1 else 0)) =
          ∑ t : BM.T, W.prob (k m).1 t * (if detDec k t = m then 1 else 0) := by
        simp
      rw [hsimpY]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpt k t) (W.nonneg _ t)
    -- Factor each t-summand by independence across j : Fin J
    have hfactor : ∀ t : BM.T,
        (∑ k : Kraw, praw k *
          (W.prob (k m).1 t * (if t ∈ (k m).2 then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase m, if t ∉ (k j).2 then (1 : ℝ) else 0)) =
        (∑ y : BM.Y, BM.P y * W.prob y t * w y t) *
          (1 - ∑ y : BM.Y, BM.P y * w y t) ^ (J - 1) := by
      intro t
      have hrew : ∀ k : Kraw,
          praw k * (W.prob (k m).1 t * (if t ∈ (k m).2 then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase m, if t ∉ (k j).2 then (1 : ℝ) else 0) =
          ∏ j : Fin J,
            (ν (k j) * if j = m then W.prob (k j).1 t * (if t ∈ (k j).2 then (1 : ℝ) else 0)
              else (if t ∉ (k j).2 then (1 : ℝ) else 0)) := by
        intro k
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [if_neg (Finset.mem_erase.mp hj).1]
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (j : Fin J) (q : BM.Y × Finset BM.T) =>
        ν q * if j = m then W.prob q.1 t * (if t ∈ q.2 then (1 : ℝ) else 0)
          else (if t ∉ q.2 then (1 : ℝ) else 0))]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      have hm_eval : (∑ q : BM.Y × Finset BM.T,
          ν q * if m = m then W.prob q.1 t * (if t ∈ q.2 then (1 : ℝ) else 0)
            else (if t ∉ q.2 then (1 : ℝ) else 0)) =
          ∑ y : BM.Y, BM.P y * W.prob y t * w y t := by
        simp only [↓reduceIte, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [ν]
        have h1 : (∑ S : Finset BM.T,
            BM.P y * ((∏ t' ∈ S, w y t') * (∏ t' ∈ Sᶜ, (1 - w y t'))) *
              (W.prob y t * (if t ∈ S then (1 : ℝ) else 0))) =
            BM.P y * W.prob y t *
              ∑ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S),
                (∏ t' ∈ S, w y t') * (∏ t' ∈ Sᶜ, (1 - w y t')) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
        rw [h1, bernoulli_subset_mem_sum]
      have hj_eval : ∀ j ∈ Finset.univ.erase m,
          (∑ q : BM.Y × Finset BM.T,
            ν q * if j = m then W.prob q.1 t * (if t ∈ q.2 then (1 : ℝ) else 0)
              else (if t ∉ q.2 then (1 : ℝ) else 0)) =
          1 - ∑ y : BM.Y, BM.P y * w y t := by
        intro j hj
        simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ y : BM.Y,
            (∑ S : Finset BM.T, ν (y, S) * (if t ∉ S then (1 : ℝ) else 0)) =
            BM.P y * (1 - w y t) := by
          intro y
          dsimp only [ν]
          have h2 : (∑ S : Finset BM.T,
              BM.P y * ((∏ t' ∈ S, w y t') * (∏ t' ∈ Sᶜ, (1 - w y t'))) *
                (if t ∉ S then (1 : ℝ) else 0)) =
              BM.P y * ∑ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∉ S),
                (∏ t' ∈ S, w y t') * (∏ t' ∈ Sᶜ, (1 - w y t')) := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
          rw [h2, bernoulli_subset_not_mem_sum]
        simp_rw [h1, mul_sub, mul_one, Finset.sum_sub_distrib, BM.P_sum]
      rw [hm_eval, Finset.prod_congr rfl hj_eval, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    refine le_trans ?_ hge1
    simp_rw [hfactor]
    have h1mB_nn : 0 ≤ 1 - B⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hB)
    calc (1 - B⁻¹) ^ (J - 1) * BM.U B
        ≤ (1 - B⁻¹) ^ (J - 1) * BM.withTrivialKey.testChannelObj w W := by
          change (1 - B⁻¹) ^ (J - 1) * BM.withTrivialKey.U B ≤ _
          rw [← hw_opt]
          exact mul_le_mul_of_nonneg_left
            (BM.withTrivialKey.testObj_le_channelObj (fun y t => (hw_feas.1 y t).1) hW)
            (pow_nonneg h1mB_nn _)
      _ = ∑ t : BM.T, (∑ y : BM.Y, BM.P y * W.prob y t * w y t) * (1 - B⁻¹) ^ (J - 1) := by
          unfold WatermarkModel.testChannelObj
          rw [Finset.sum_comm, ← Finset.sum_mul, mul_comm]
      _ ≤ ∑ t : BM.T, (∑ y : BM.Y, BM.P y * W.prob y t * w y t) *
            (1 - ∑ y : BM.Y, BM.P y * w y t) ^ (J - 1) := by
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
            (Finset.sum_nonneg fun y _ =>
              mul_nonneg (mul_nonneg (le_of_lt (BM.P_pos y)) (W.nonneg y t)) (hw_feas.1 y t).1)
          exact pow_le_pow_left₀ h1mB_nn (by linarith [hw_feas.2 t]) _
  exact ⟨K, inferInstance, inferInstance, p, hp_pos, hp_sum, C, hExact, hErr⟩

/-! ### Part 4: Unrestricted-key capacity threshold (Theorem 2, first part) -/

/-- Rate `R ≥ 0` is achievable with freely chosen discrete keys and exact cover. -/
def IsUnrestrictedAchievableRate (BM : ℕ → BaseWatermarkModel) (R : ℝ) : Prop :=
  ∃ (K : ℕ → Type) (hC : ∀ n, Countable (K n)) (hD : ∀ n, DecidableEq (K n))
    (p : ∀ n, K n → ℝ) (hp_pos : ∀ n k, 0 < p n k) (hp_sum : ∀ n, HasSum (p n) 1),
    @IsExactAchievableRate (fun n => @BaseWatermarkModel.withKey (BM n) (K n) (hC n) (hD n)
      (p n) (hp_pos n) (hp_sum n)) R

/-- Rate `R ≥ 0` is achievable with freely chosen discrete keys and vanishing TV. -/
def IsUnrestrictedTVAchievableRate (BM : ℕ → BaseWatermarkModel) (R : ℝ) : Prop :=
  ∃ (K : ℕ → Type) (hC : ∀ n, Countable (K n)) (hD : ∀ n, DecidableEq (K n))
    (p : ∀ n, K n → ℝ) (hp_pos : ∀ n k, 0 < p n k) (hp_sum : ∀ n, HasSum (p n) 1),
    @IsTVAchievableRate (fun n => @BaseWatermarkModel.withKey (BM n) (K n) (hC n) (hD n)
      (p n) (hp_pos n) (hp_sum n)) R

/-- Set of rates where `U_n(2^{nR}) → 1`. -/
def TestRateSet (BM : ℕ → BaseWatermarkModel) : Set ℝ :=
  {R : ℝ | 0 ≤ R ∧ Filter.Tendsto (fun n : ℕ => (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R)))
    Filter.atTop (nhds 1)}

/-- Unrestricted-key capacity in `ENNReal` (well-defined even without alphabet growth bounds). -/
noncomputable def unrestrictedCapacityENN (BM : ℕ → BaseWatermarkModel) : ENNReal :=
  sSup ((fun R : ℝ => ENNReal.ofReal R) '' {R : ℝ | IsUnrestrictedAchievableRate BM R})

/-- Test threshold in `ENNReal`. -/
noncomputable def testThresholdENN (BM : ℕ → BaseWatermarkModel) : ENNReal :=
  sSup ((fun R : ℝ => ENNReal.ofReal R) '' TestRateSet BM)

/-- Test threshold in `ℝ`. -/
noncomputable def testThreshold (BM : ℕ → BaseWatermarkModel) : ℝ :=
  sSup (TestRateSet BM)

lemma isUnrestrictedAchievableRate_iff_tv (BM : ℕ → BaseWatermarkModel) (R : ℝ) :
    IsUnrestrictedAchievableRate BM R ↔ IsUnrestrictedTVAchievableRate BM R := by
  constructor
  · rintro ⟨K, hC, hD, p, hp_pos, hp_sum, hAch⟩
    exact ⟨K, hC, hD, p, hp_pos, hp_sum,
      (isExactAchievableRate_iff_isTVAchievableRate _ R).mp hAch⟩
  · rintro ⟨K, hC, hD, p, hp_pos, hp_sum, hAch⟩
    exact ⟨K, hC, hD, p, hp_pos, hp_sum,
      (isExactAchievableRate_iff_isTVAchievableRate _ R).mpr hAch⟩

/-- Converse for unrestricted keys (no growth condition). -/
lemma mem_testRateSet_of_lt_unrestricted {BM : ℕ → BaseWatermarkModel} {R R' : ℝ}
    (hAch : IsUnrestrictedAchievableRate BM R) (hR'0 : 0 ≤ R') (hR'lt : R' < R) :
    R' ∈ TestRateSet BM := by
  rcases hAch with ⟨K, hC, hD, p, hp_pos, hp_sum, hEx⟩
  let M : ℕ → WatermarkModel := fun n =>
    @BaseWatermarkModel.withKey (BM n) (K n) (hC n) (hD n) (p n) (hp_pos n) (hp_sum n)
  have hP := mem_packingRateSet_of_lt_achievable (M := M) hEx hR'0 hR'lt
  refine ⟨hR'0, ?_⟩
  have hge : ∀ᶠ n in Filter.atTop,
      (M n).V ((2 : ℝ) ^ ((n : ℝ) * R')) ≤ (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R')) :=
    Filter.Eventually.of_forall fun n =>
      packingVal_le_testVal (M n) (Real.rpow_pos_of_pos (by norm_num) _)
  have hle : ∀ᶠ n in Filter.atTop, (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R')) ≤ 1 :=
    Filter.Eventually.of_forall fun n =>
      (BM n).withTrivialKey.U_le_one (Real.rpow_pos_of_pos (by norm_num) _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hP.2 tendsto_const_nhds hge hle

/-- Achievability for unrestricted keys (no alphabet growth condition). -/
lemma isUnrestrictedAchievableRate_of_lt_test {BM : ℕ → BaseWatermarkModel} {R R₀ : ℝ}
    (hR₀ : R₀ ∈ TestRateSet BM) (hR0 : 0 ≤ R) (hRlt : R < R₀) :
    IsUnrestrictedAchievableRate BM R := by
  let J : ℕ → ℕ := fun n => max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have hJ : ∀ n, 0 < J n := fun n => lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  let B : ℕ → ℝ := fun n => (2 : ℝ) ^ ((n : ℝ) * R₀)
  have hB1 : ∀ n, 1 ≤ B n := fun n =>
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR₀.1)
  -- For each n, apply unrestricted_key_achievability
  have hex : ∀ n, ∃ (K : Type) (_ : Countable K) (_ : DecidableEq K) (p : K → ℝ)
      (hp_pos : ∀ k, 0 < p k) (hp_sum : HasSum p 1)
      (C : ((BM n).withKey K p hp_pos hp_sum).Code (J n)),
      C.IsExact ∧ C.HasErrorAtMost (1 - (1 - (B n)⁻¹) ^ (J n - 1) * (BM n).U (B n)) :=
    fun n => unrestricted_key_achievability (BM n) (hJ n) (hB1 n)
  choose K hC hD p hp_pos hp_sum C hExact hErr using hex
  refine ⟨K, hC, hD, p, hp_pos, hp_sum, hR0, J, hJ, C,
    fun n => 1 - (1 - (B n)⁻¹) ^ (J n - 1) * (BM n).U (B n), hExact, hErr, ?_, ?_⟩
  · -- Error tends to 0 since J_n / B_n → 0 and U_n(B_n) → 1
    have hgap : 0 < (R₀ - R) * Real.log 2 := mul_pos (sub_pos.mpr hRlt) (Real.log_pos (by norm_num))
    have hratio_tend : Filter.Tendsto (fun n : ℕ => (J n : ℝ) / B n) Filter.atTop (nhds 0) := by
      have hge0 : ∀ᶠ n in Filter.atTop, (0 : ℝ) ≤ (J n : ℝ) / B n :=
        Filter.Eventually.of_forall fun n => by positivity
      have hle_exp : ∀ᶠ n in Filter.atTop,
          (J n : ℝ) / B n ≤ Real.exp (-((R₀ - R) * Real.log 2) * (n : ℝ)) := by
        filter_upwards with n
        have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
          Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR0)
        have hJle : (J n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
          dsimp [J]; rw [Nat.cast_max, Nat.cast_one]
          exact max_le h2R_ge1 (Nat.floor_le (by positivity))
        calc (J n : ℝ) / B n ≤ (2 : ℝ) ^ ((n : ℝ) * R) / (2 : ℝ) ^ ((n : ℝ) * R₀) :=
              div_le_div_of_nonneg_right hJle (by positivity)
          _ = Real.exp (-((R₀ - R) * Real.log 2) * (n : ℝ)) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
                Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub]
              congr 1; ring
      have htend0 : Filter.Tendsto
          (fun n : ℕ => Real.exp (-((R₀ - R) * Real.log 2) * (n : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap) tendsto_natCast_atTop_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0 hge0 hle_exp
    -- Bernoulli's inequality: (1 - B⁻¹)^(J - 1) ≥ 1 - J / B
    have hpow_tend : Filter.Tendsto (fun n : ℕ => (1 - (B n)⁻¹) ^ (J n - 1))
        Filter.atTop (nhds 1) := by
      have hge : ∀ᶠ n in Filter.atTop, 1 - (J n : ℝ) / B n ≤ (1 - (B n)⁻¹) ^ (J n - 1) := by
        filter_upwards with n
        have hbern : 1 + ((J n - 1 : ℕ) : ℝ) * (-(B n)⁻¹) ≤ (1 + (-(B n)⁻¹)) ^ (J n - 1) :=
          one_add_mul_le_pow (by linarith [inv_le_one_of_one_le₀ (hB1 n)]) (J n - 1)
        have hJm : ((J n - 1 : ℕ) : ℝ) ≤ (J n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        have hinv_nn : 0 ≤ (B n)⁻¹ := inv_nonneg.mpr (by linarith [hB1 n])
        have h1 : (1 - (B n)⁻¹) ^ (J n - 1) = (1 + (-(B n)⁻¹)) ^ (J n - 1) := by ring
        rw [h1]
        have : ((J n - 1 : ℕ) : ℝ) * (B n)⁻¹ ≤ (J n : ℝ) / B n := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hJm hinv_nn
        linarith
      have hle : ∀ᶠ n in Filter.atTop, (1 - (B n)⁻¹) ^ (J n - 1) ≤ 1 :=
        Filter.Eventually.of_forall fun n =>
          pow_le_one₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ (hB1 n)))
            (by linarith [inv_nonneg.mpr (show 0 ≤ B n by linarith [hB1 n])])
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hratio_tend)
        tendsto_const_nhds hge hle
    have hprod := hpow_tend.mul hR₀.2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hprod
  · -- Rate lower bound liminf n⁻¹ log₂ J_n ≥ R
    intro R' hR'
    by_cases hRpos : 0 < R
    · have hgap : 0 < R - R' := sub_pos.mpr hR'
      have hev_inv : ∀ᶠ (n : ℕ) in Filter.atTop, (1 : ℝ) / (n : ℝ) ≤ R - R' :=
        tendsto_one_div_atTop_nhds_zero_nat.eventually (Iic_mem_nhds hgap)
      have hev_pow : ∀ᶠ (n : ℕ) in Filter.atTop, (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        have : Filter.Tendsto (fun n : ℕ => (n : ℝ) * R) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hRpos tendsto_natCast_atTop_atTop
        filter_upwards [this.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
      filter_upwards [hev_inv, hev_pow, Filter.eventually_ge_atTop 1] with n h1n h2pow hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hJge : (2 : ℝ) ^ ((n : ℝ) * R - 1) ≤ (J n : ℝ) := by
        have hfloor : (2 : ℝ) ^ ((n : ℝ) * R) - 1 ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
          le_of_lt (Nat.sub_one_lt_floor _)
        have hhalf : (2 : ℝ) ^ ((n : ℝ) * R - 1) ≤ (2 : ℝ) ^ ((n : ℝ) * R) - 1 := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; linarith
        dsimp [J]; rw [Nat.cast_max]
        exact le_trans hhalf (le_trans hfloor (le_max_right _ _))
      have hlogJ : (n : ℝ) * R - 1 ≤ Real.logb 2 (J n : ℝ) := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (Real.rpow_pos_of_pos (by norm_num) _) hJge
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have hdiv := div_le_div_of_nonneg_right hlogJ (le_of_lt hn_pos)
      rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos),
        div_eq_inv_mul (Real.logb 2 (J n : ℝ))] at hdiv
      linarith
    · have hReq0 : R = 0 := le_antisymm (not_lt.mp hRpos) hR0
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      have h1le : (1 : ℝ) ≤ (J n : ℝ) := Nat.one_le_cast.mpr (hJ n)
      have hlog_nn : 0 ≤ Real.logb 2 (J n : ℝ) := Real.logb_nonneg (by norm_num) h1le
      have hprod_nn : 0 ≤ (n : ℝ)⁻¹ * Real.logb 2 (J n : ℝ) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hlog_nn
      linarith

/-- **Theorem 2 (Unrestricted-key capacity, no alphabet growth condition):**
In `ENNReal`, the unrestricted-key capacity equals `sup {R ≥ 0 : U_n(2^{nR}) → 1}`. -/
theorem theorem2_unrestricted_capacity (BM : ℕ → BaseWatermarkModel) :
    unrestrictedCapacityENN BM = testThresholdENN BM := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨R, hR, rfl⟩
    dsimp only
    by_cases hR0 : R ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr hR0]; exact zero_le
    · push Not at hR0
      refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
      have hxf : x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hx (by exact le_rfl))
      let R' : ℝ := x.toReal
      have hR'0 : 0 ≤ R' := ENNReal.toReal_nonneg
      have hR'lt : R' < R := by
        have hx' : x = ENNReal.ofReal R' := (ENNReal.ofReal_toReal hxf).symm
        rw [hx'] at hx
        exact (ENNReal.ofReal_lt_ofReal_iff hR0).mp hx
      have hmem := mem_testRateSet_of_lt_unrestricted hR hR'0 hR'lt
      unfold testThresholdENN
      simpa [R', ENNReal.ofReal_toReal hxf] using
        (le_sSup (s := (fun R : ℝ => ENNReal.ofReal R) '' TestRateSet BM) ⟨R', hmem, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨R₀, hR₀, rfl⟩
    dsimp only
    by_cases hR0 : R₀ ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr hR0]; exact zero_le
    · push Not at hR0
      refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
      have hxf : x ≠ ⊤ := ne_top_of_lt hx
      let R : ℝ := x.toReal
      have hR_nn : 0 ≤ R := ENNReal.toReal_nonneg
      have hR_lt : R < R₀ := by
        have hx' : x = ENNReal.ofReal R := (ENNReal.ofReal_toReal hxf).symm
        rw [hx'] at hx
        exact (ENNReal.ofReal_lt_ofReal_iff hR0).mp hx
      have hAch := isUnrestrictedAchievableRate_of_lt_test hR₀ hR_nn hR_lt
      unfold unrestrictedCapacityENN
      simpa [R, ENNReal.ofReal_toReal hxf] using
        (le_sSup (s := (fun R : ℝ => ENNReal.ofReal R) '' {R : ℝ | IsUnrestrictedAchievableRate BM R})
          ⟨R, hAch, rfl⟩)

/-! ### Part 5: Short uniform key construction (Theorem 2, second part) -/

/-- Number of uniform key bits `⌈log₂(n |Y|)⌉` (for `n ≥ 2`). -/
noncomputable def shortKeyBits (BM : BaseWatermarkModel) (n : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 ((n : ℝ) * (Fintype.card BM.Y : ℝ)))

/-- **Short uniform key packing bound:** For `n ≥ 2` and a uniform key of `L ≥ n |Y|`
values (in particular `L = 2 ^ ⌈log₂(n |Y|)⌉`), `V_unif(B) ≥ U(B) - 2 / n`. -/
theorem short_uniform_key_packing (BM : BaseWatermarkModel) {n L : ℕ}
    (hn : 2 ≤ n) (hL : 0 < L)
    (hL_ge : (n : ℝ) * (Fintype.card BM.Y : ℝ) ≤ (L : ℝ)) {B : ℝ} (hB : 0 < B) :
    BM.U B - 2 / (n : ℝ) ≤ (BM.withUniformKey L hL).V B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hY_pos : (0 : ℝ) < (Fintype.card BM.Y : ℝ) := Nat.cast_pos.mpr BM.withTrivialKey.cardY_pos
  have hY1 : (1 : ℝ) ≤ (Fintype.card BM.Y : ℝ) := Nat.one_le_cast.mpr BM.withTrivialKey.cardY_pos
  let p : ℝ := (L : ℝ)⁻¹
  have hp_pos : 0 < p := inv_pos.mpr hL_pos
  have hp_le : p ≤ 1 / ((n : ℝ) * (Fintype.card BM.Y : ℝ)) := by
    dsimp [p]; rw [one_div]; exact inv_anti₀ (by positivity) hL_ge
  have hp_le_invn : p ≤ (n : ℝ)⁻¹ := by
    calc p ≤ 1 / ((n : ℝ) * (Fintype.card BM.Y : ℝ)) := hp_le
      _ ≤ 1 / ((n : ℝ) * 1) := by gcongr
      _ = (n : ℝ)⁻¹ := by simp
  have h1mn_nn : 0 ≤ 1 - (n : ℝ)⁻¹ := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [inv_le_one_of_one_le₀ this]
  obtain ⟨w, hw_feas, hw_opt⟩ := BM.withTrivialKey.exists_optimal_test hB
  -- Conditional set law μ_y(S) for each y
  let bern : BM.Y → Finset BM.T → ℝ := fun y S =>
    (∏ t ∈ S, w y t) * (∏ t ∈ Sᶜ, (1 - w y t))
  have hbern_nn : ∀ y S, 0 ≤ bern y S := fun y S =>
    mul_nonneg (Finset.prod_nonneg fun t _ => (hw_feas.1 y t).1)
      (Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hw_feas.1 y t).2)
  let μy : BM.Y → Finset BM.T → ℝ := fun y S =>
    if p ≤ BM.P y then
      (1 - (n : ℝ)⁻¹) * bern y S + (if S = ∅ then (n : ℝ)⁻¹ else 0)
    else
      if S = ∅ then 1 else 0
  have hμy_nn : ∀ y S, 0 ≤ μy y S := fun y S => by
    dsimp only [μy]; split_ifs
    · exact add_nonneg (mul_nonneg h1mn_nn (hbern_nn y S)) (inv_nonneg.mpr (le_of_lt hn_pos))
    · rw [add_zero]; exact mul_nonneg h1mn_nn (hbern_nn y S)
    · norm_num
    · norm_num
  have hμy_sum : ∀ y, ∑ S : Finset BM.T, μy y S = 1 := fun y => by
    dsimp only [μy]
    by_cases hpy : p ≤ BM.P y
    · simp only [hpy, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [bernoulli_subset_sum_one (w y)]
      simp
    · simp [hpy]
  have hμy_empty_ge : ∀ y, (n : ℝ)⁻¹ ≤ μy y ∅ := fun y => by
    dsimp only [μy]
    by_cases hpy : p ≤ BM.P y
    · simp only [hpy, ↓reduceIte]
      linarith [mul_nonneg h1mn_nn (hbern_nn y ∅)]
    · simp only [hpy, ↓reduceIte]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact inv_le_one_of_one_le₀ this
  -- Build the packing π for M = BM.withUniformKey L hL
  let M := BM.withUniformKey L hL
  let π : M.Packing B :=
    { a := fun _ S => ∑ y : BM.Y, BM.P y * μy y S
      x := fun _ S y => BM.P y * μy y S
      a_nonneg := fun _ S => Finset.sum_nonneg fun y _ => mul_nonneg (le_of_lt (BM.P_pos y)) (hμy_nn y S)
      x_nonneg := fun _ S y => mul_nonneg (le_of_lt (BM.P_pos y)) (hμy_nn y S)
      a_sum := fun _ => by
        show ∑ S : Finset BM.T, ∑ y : BM.Y, BM.P y * μy y S = 1
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hμy_sum, mul_one]
        exact BM.P_sum
      a_budget := fun _ t => by
        show ∑ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S), ∑ y : BM.Y, BM.P y * μy y S ≤ B⁻¹
        rw [Finset.sum_comm]
        calc ∑ y : BM.Y, ∑ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S), BM.P y * μy y S
            ≤ ∑ y : BM.Y, BM.P y * w y t := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (BM.P_pos y))
              have hne_empty : ∀ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S), S ≠ ∅ :=
                fun S hS => Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2
              by_cases hpy : p ≤ BM.P y
              · have hsum_eq : (∑ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S), μy y S) =
                    (1 - (n : ℝ)⁻¹) * w y t := by
                  have hpt : ∀ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S),
                      μy y S = (1 - (n : ℝ)⁻¹) * bern y S := fun S hS => by
                    dsimp only [μy]; rw [if_pos hpy, if_neg (hne_empty S hS), add_zero]
                  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, bernoulli_subset_mem_sum (w y) t]
                rw [hsum_eq]
                exact mul_le_of_le_one_left (hw_feas.1 y t).1 (by linarith [inv_nonneg.mpr (le_of_lt hn_pos)])
              · have hsum_eq : (∑ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S), μy y S) = 0 := by
                  refine Finset.sum_eq_zero fun S hS => ?_
                  dsimp only [μy]; rw [if_neg hpy, if_neg (hne_empty S hS)]
                rw [hsum_eq]; exact (hw_feas.1 y t).1
          _ ≤ B⁻¹ := hw_feas.2 t
      x_sum_y := fun _ _ => rfl
      x_dom := fun _ S y => by
        show p * (BM.P y * μy y S) ≤ (∑ y' : BM.Y, BM.P y' * μy y' S) * BM.P y
        by_cases hpy : p ≤ BM.P y
        · have hx_le_a : BM.P y * μy y S ≤ ∑ y' : BM.Y, BM.P y' * μy y' S :=
            Finset.single_le_sum (fun y' _ => mul_nonneg (le_of_lt (BM.P_pos y')) (hμy_nn y' S))
              (Finset.mem_univ y)
          calc p * (BM.P y * μy y S)
              ≤ BM.P y * (BM.P y * μy y S) :=
                mul_le_mul_of_nonneg_right hpy (mul_nonneg (le_of_lt (BM.P_pos y)) (hμy_nn y S))
            _ ≤ BM.P y * (∑ y' : BM.Y, BM.P y' * μy y' S) :=
                mul_le_mul_of_nonneg_left hx_le_a (le_of_lt (BM.P_pos y))
            _ = (∑ y' : BM.Y, BM.P y' * μy y' S) * BM.P y := mul_comm _ _
        · by_cases hS : S = ∅
          · subst hS
            have hμ1 : μy y ∅ = 1 := by dsimp only [μy]; simp [hpy]
            have ha_ge : (n : ℝ)⁻¹ ≤ ∑ y' : BM.Y, BM.P y' * μy y' ∅ := by
              calc (n : ℝ)⁻¹ = (∑ y' : BM.Y, BM.P y') * (n : ℝ)⁻¹ := by rw [BM.P_sum, one_mul]
                _ = ∑ y' : BM.Y, BM.P y' * (n : ℝ)⁻¹ := Finset.sum_mul _ _ _
                _ ≤ ∑ y' : BM.Y, BM.P y' * μy y' ∅ :=
                    Finset.sum_le_sum fun y' _ =>
                      mul_le_mul_of_nonneg_left (hμy_empty_ge y') (le_of_lt (BM.P_pos y'))
            rw [hμ1, mul_one]
            exact mul_le_mul_of_nonneg_right (le_trans hp_le_invn ha_ge) (le_of_lt (BM.P_pos y))
          · have hμ0 : μy y S = 0 := by dsimp only [μy]; simp only [hpy, hS, ↓reduceIte]
            rw [hμ0, mul_zero, mul_zero]
            exact mul_nonneg (Finset.sum_nonneg fun y' _ =>
              mul_nonneg (le_of_lt (BM.P_pos y')) (hμy_nn y' S)) (le_of_lt (BM.P_pos y))
      x_cover := fun y => by
        have hconst : ∀ k : Fin L, (∑ S : Finset BM.T, M.p k * (BM.P y * μy y S)) = p * BM.P y := by
          intro k
          change ∑ S : Finset BM.T, p * (BM.P y * μy y S) = p * BM.P y
          rw [← Finset.mul_sum, ← Finset.mul_sum, hμy_sum, mul_one]
        change HasSum (fun k : Fin L => ∑ S : Finset BM.T, M.p k * (BM.P y * μy y S)) (BM.P y)
        simp_rw [hconst]
        have hsum : ∑ _k : Fin L, p * BM.P y = BM.P y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          dsimp [p]
          rw [mul_inv_cancel₀ (ne_of_gt hL_pos), one_mul]
        have hfin : HasSum (fun _ : Fin L => p * BM.P y) (∑ _k : Fin L, p * BM.P y) :=
          hasSum_fintype (fun _ : Fin L => p * BM.P y)
        rwa [hsum] at hfin }
  refine le_trans ?_ π.obj_le_V
  refine π.le_obj fun W hW => ?_
  -- Evaluate π.channelObj W
  have heval : π.channelObj W =
      (1 - (n : ℝ)⁻¹) * ∑ y : BM.Y, if p ≤ BM.P y then
        BM.P y * ∑ t : BM.T, W.prob y t * w y t else 0 := by
    unfold WatermarkModel.Packing.channelObj
    change (∑' k : Fin L, M.p k * ∑ S : Finset BM.T, ∑ y : BM.Y, π.x k S y * W.probSet y S) = _
    rw [tsum_fintype]
    have hconst : ∀ k : Fin L,
        M.p k * ∑ S : Finset BM.T, ∑ y : BM.Y, π.x k S y * W.probSet y S =
        p * ((1 - (n : ℝ)⁻¹) * ∑ y : BM.Y, if p ≤ BM.P y then
          BM.P y * ∑ t : BM.T, W.prob y t * w y t else 0) := by
      intro k
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      -- Expand W.probSet y S = ∑_{t ∈ S} W.prob y t
      have h1 : ∑ S : Finset BM.T, BM.P y * μy y S * W.probSet y S =
          BM.P y * ∑ t : BM.T, W.prob y t *
            ∑ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S), μy y S := by
        have hrew : ∀ S : Finset BM.T, BM.P y * μy y S * W.probSet y S =
            ∑ t : BM.T, if t ∈ S then BM.P y * W.prob y t * μy y S else 0 := by
          intro S; unfold Channel.probSet
          rw [Finset.mul_sum, ← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun t _ => by ring
        simp_rw [hrew]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      rw [h1]
      by_cases hpy : p ≤ BM.P y
      · rw [if_pos hpy]
        have hinner : ∀ t : BM.T,
            (∑ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S), μy y S) =
            (1 - (n : ℝ)⁻¹) * w y t := by
          intro t
          have hpt : ∀ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S),
              μy y S = (1 - (n : ℝ)⁻¹) * bern y S := fun S hS => by
            dsimp only [μy]
            rw [if_pos hpy, if_neg (Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2), add_zero]
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, bernoulli_subset_mem_sum (w y) t]
        simp_rw [hinner]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      · rw [if_neg hpy, mul_zero]
        have hinner : ∀ t : BM.T,
            (∑ S ∈ Finset.univ.filter (fun S : Finset BM.T => t ∈ S), μy y S) = 0 := by
          intro t
          refine Finset.sum_eq_zero fun S hS => ?_
          dsimp only [μy]
          rw [if_neg hpy, if_neg (Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2)]
        simp [hinner]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    dsimp [p]
    rw [mul_inv_cancel₀ (ne_of_gt hL_pos), one_mul]
  rw [heval]
  -- Lower bound: lost success ≤ 1/n + |Y| p ≤ 2/n
  have hsmall : ∑ y : BM.Y, (if ¬ p ≤ BM.P y then BM.P y * ∑ t : BM.T, W.prob y t * w y t else 0) ≤
      (n : ℝ)⁻¹ := by
    calc ∑ y : BM.Y, (if ¬ p ≤ BM.P y then BM.P y * ∑ t : BM.T, W.prob y t * w y t else 0)
        ≤ ∑ _y : BM.Y, p := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hpy : p ≤ BM.P y
          · simp only [hpy, not_true_eq_false, ↓reduceIte]; exact le_of_lt hp_pos
          · simp only [hpy, not_false_eq_true, ↓reduceIte]
            have hlt : BM.P y < p := not_le.mp hpy
            have hW_le : ∑ t : BM.T, W.prob y t * w y t ≤ 1 := by
              calc ∑ t : BM.T, W.prob y t * w y t
                  ≤ ∑ t : BM.T, W.prob y t * 1 :=
                    Finset.sum_le_sum fun t _ =>
                      mul_le_mul_of_nonneg_left (hw_feas.1 y t).2 (W.nonneg y t)
                _ = 1 := by simp only [mul_one]; exact W.sum_one y
            exact le_trans (mul_le_of_le_one_right (le_of_lt (BM.P_pos y)) hW_le) (le_of_lt hlt)
      _ = (Fintype.card BM.Y : ℝ) * p := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card BM.Y : ℝ) * (1 / ((n : ℝ) * (Fintype.card BM.Y : ℝ))) :=
          mul_le_mul_of_nonneg_left hp_le (le_of_lt hY_pos)
      _ = (n : ℝ)⁻¹ := by field_simp [ne_of_gt hn_pos, ne_of_gt hY_pos]
  have hsplit : BM.withTrivialKey.testChannelObj w W =
      (∑ y : BM.Y, if p ≤ BM.P y then BM.P y * ∑ t : BM.T, W.prob y t * w y t else 0) +
      (∑ y : BM.Y, if ¬ p ≤ BM.P y then BM.P y * ∑ t : BM.T, W.prob y t * w y t else 0) := by
    change ∑ y : BM.Y, ∑ t : BM.T, BM.P y * W.prob y t * w y t = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmul : ∑ t : BM.T, BM.P y * W.prob y t * w y t = BM.P y * ∑ t : BM.T, W.prob y t * w y t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hmul]
    by_cases hpy : p ≤ BM.P y <;> simp [hpy]
  have hbig_le1 : ∑ y : BM.Y, (if p ≤ BM.P y then BM.P y * ∑ t : BM.T, W.prob y t * w y t else 0) ≤ 1 := by
    have hle := BM.withTrivialKey.testChannelObj_le_one (fun y t => (hw_feas.1 y t).2) W
    have hnn : 0 ≤ ∑ y : BM.Y, (if ¬ p ≤ BM.P y then BM.P y * ∑ t : BM.T, W.prob y t * w y t else 0) :=
      Finset.sum_nonneg fun y _ => by
        by_cases hpy : p ≤ BM.P y
        · simp [hpy]
        · simp only [hpy, not_false_eq_true, ↓reduceIte]
          exact mul_nonneg (le_of_lt (BM.P_pos y))
            (Finset.sum_nonneg fun t _ => mul_nonneg (W.nonneg y t) (hw_feas.1 y t).1)
    linarith
  have hU_le : BM.U B ≤ BM.withTrivialKey.testChannelObj w W := by
    change BM.withTrivialKey.U B ≤ BM.withTrivialKey.testChannelObj w W
    rw [← hw_opt]
    exact BM.withTrivialKey.testObj_le_channelObj (fun y t => (hw_feas.1 y t).1) hW
  have h2div : 2 / (n : ℝ) = 2 * (n : ℝ)⁻¹ := by ring
  nlinarith

/-- **Theorem 2 (Short uniform key sufficiency under `ln H_n = O(n)`):**
When `ln H_n = O(n)`, a uniform key of `⌈log₂(n |Y_n|)⌉` bits for `n ≥ 2` achieves
the full unrestricted-key capacity `sup {R ≥ 0 : U_n(2^{nR}) → 1}`. -/
theorem theorem2_short_uniform_key {BM : ℕ → BaseWatermarkModel}
    (hGrowth : HasExpAlphabetGrowth (fun n => (BM n).withTrivialKey)) :
    let L : ℕ → ℕ := fun n => 2 ^ shortKeyBits (BM n) (max 2 n)
    let M_unif : ℕ → WatermarkModel := fun n => (BM n).withUniformKey (L n) (by positivity)
    exactCapacity M_unif = testThreshold BM ∧ tvCapacity M_unif = testThreshold BM := by
  intro L M_unif
  have hGrowth_unif : HasExpAlphabetGrowth M_unif := hGrowth
  have hCor1 := corollary1_operational_threshold hGrowth_unif
  -- Show PackingRateSet M_unif = TestRateSet BM
  have hSetEq : PackingRateSet M_unif = TestRateSet BM := by
    ext R
    simp only [PackingRateSet, TestRateSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hR0, hTend⟩
      refine ⟨hR0, ?_⟩
      have hge : ∀ᶠ n in Filter.atTop,
          (M_unif n).V ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R)) :=
        Filter.Eventually.of_forall fun n =>
          packingVal_le_testVal (M_unif n) (Real.rpow_pos_of_pos (by norm_num) _)
      have hle : ∀ᶠ n in Filter.atTop, (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ 1 :=
        Filter.Eventually.of_forall fun n =>
          (BM n).withTrivialKey.U_le_one (Real.rpow_pos_of_pos (by norm_num) _)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hTend tendsto_const_nhds hge hle
    · rintro ⟨hR0, hTend⟩
      refine ⟨hR0, ?_⟩
      have hge : ∀ᶠ n in Filter.atTop,
          (BM n).U ((2 : ℝ) ^ ((n : ℝ) * R)) - 2 / (n : ℝ) ≤
            (M_unif n).V ((2 : ℝ) ^ ((n : ℝ) * R)) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hmax : max 2 n = n := max_eq_right hn
        have hL_ge : (n : ℝ) * (Fintype.card (BM n).Y : ℝ) ≤ (L n : ℝ) := by
          dsimp only [L]
          rw [hmax]
          have hpos : 0 < (n : ℝ) * (Fintype.card (BM n).Y : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hY_pos : (0 : ℝ) < (Fintype.card (BM n).Y : ℝ) :=
              Nat.cast_pos.mpr (BM n).withTrivialKey.cardY_pos
            positivity
          calc (n : ℝ) * (Fintype.card (BM n).Y : ℝ)
              = (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) * (Fintype.card (BM n).Y : ℝ))) :=
                (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
            _ ≤ (2 : ℝ) ^ (shortKeyBits (BM n) n : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
            _ = ((2 ^ shortKeyBits (BM n) n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
        exact short_uniform_key_packing (BM n) hn (by positivity) hL_ge
          (Real.rpow_pos_of_pos (by norm_num) _)
      have hle : ∀ᶠ n in Filter.atTop, (M_unif n).V ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ 1 :=
        Filter.Eventually.of_forall fun n =>
          (M_unif n).V_le_one (Real.rpow_pos_of_pos (by norm_num) _)
      have h2n : Filter.Tendsto (fun n : ℕ => 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hTend.sub h2n)
        tendsto_const_nhds hge hle
  have hThresh : packingThreshold M_unif = testThreshold BM := by
    unfold packingThreshold testThreshold
    rw [hSetEq]
  rw [hThresh] at hCor1
  exact hCor1

end InfoTheory.PaperProofs.WatermarkPacking
