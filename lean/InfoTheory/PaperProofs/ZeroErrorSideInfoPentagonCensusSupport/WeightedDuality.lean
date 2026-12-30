import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.Toolkit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weighted-Capacity Duality (Proposition 1)

This module defines the weighted independence number `A_j(G, p)` and weighted Shannon
capacity `Θ_G(p) = sup_{j ≥ 1} A_j(G, p)^{1/j}`, and proves **Proposition 1** from
`MartonSimonyiInput` (Marton 1993 / Simonyi 2003 / Vrana 2021):

- `weightedIndepNumber_supermul`: `A_j(G, p) * A_r(G, p) ≤ A_{j+r}(G, p)`.
- `chiInf_eq_weightedCapacity_dual`: `χ_∞(G) = sSup { 1 / Θ_G(p) | p : ProbDist V }`.
- `chiInf_le_inv_of_weighted_cover`: if `ρ > 0` and for every `p : ProbDist V` there exists
  `j ∈ Finset.Icc 1 m` with `ρ ^ j ≤ A_j(G, p)`, then `χ_∞(G) ≤ 1 / ρ`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-- Product probability weight `p^{⊗ j}(x) = ∏_{t : Fin j} p(x_t)`. -/
def iidProbWeight {V : Type*} [Fintype V] (p : ProbDist V) (j : ℕ) (x : Fin j → V) : ℝ :=
  ∏ t : Fin j, p.pmf (x t)

theorem iidProbWeight_nonneg {V : Type*} [Fintype V] (p : ProbDist V) (j : ℕ) (x : Fin j → V) :
    0 ≤ iidProbWeight p j x :=
  Finset.prod_nonneg fun t _ => p.nonneg (x t)

theorem sum_iidProbWeight {V : Type*} [Fintype V] (p : ProbDist V) (j : ℕ) :
    ∑ x : Fin j → V, iidProbWeight p j x = 1 := by
  unfold iidProbWeight
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [p.sum_one]

/-- Maximum `p^{⊗ j}`-mass of an independent set in `G^{⊠ j}`: `A_j(G, p)`. -/
noncomputable def weightedIndepNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (j : ℕ) (p : ProbDist V) : ℝ :=
  sSup { r : ℝ | ∃ I : Finset (Fin j → V),
    IsIndepSet (strongPower G j) I ∧ r = ∑ x ∈ I, iidProbWeight p j x }

private theorem weightedIndepNumber_set_finite {V : Type*} [Fintype V]
    (G : SimpleGraph V) (j : ℕ) (p : ProbDist V) :
    { r : ℝ | ∃ I : Finset (Fin j → V),
      IsIndepSet (strongPower G j) I ∧ r = ∑ x ∈ I, iidProbWeight p j x }.Finite := by
  refine ((Set.finite_univ (α := Finset (Fin j → V))).image
    (fun I : Finset (Fin j → V) => ∑ x ∈ I, iidProbWeight p j x)).subset ?_
  rintro r ⟨I, -, rfl⟩
  exact ⟨I, Set.mem_univ _, rfl⟩

private theorem weightedIndepNumber_set_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (j : ℕ) (p : ProbDist V) :
    { r : ℝ | ∃ I : Finset (Fin j → V),
      IsIndepSet (strongPower G j) I ∧ r = ∑ x ∈ I, iidProbWeight p j x }.Nonempty :=
  ⟨0, ∅, fun _ h => by simp at h, by simp⟩

theorem exists_indepSet_eq_weightedIndepNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (j : ℕ) (p : ProbDist V) :
    ∃ I : Finset (Fin j → V), IsIndepSet (strongPower G j) I ∧
      ∑ x ∈ I, iidProbWeight p j x = weightedIndepNumber G j p := by
  have hmem := (weightedIndepNumber_set_finite G j p).isCompact.sSup_mem
    (weightedIndepNumber_set_nonempty G j p)
  obtain ⟨I, hI, heq⟩ := hmem
  exact ⟨I, hI, heq.symm⟩

theorem sum_le_weightedIndepNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (j : ℕ) (p : ProbDist V)
    {I : Finset (Fin j → V)} (hI : IsIndepSet (strongPower G j) I) :
    ∑ x ∈ I, iidProbWeight p j x ≤ weightedIndepNumber G j p :=
  le_csSup (weightedIndepNumber_set_finite G j p).bddAbove ⟨I, hI, rfl⟩

theorem weightedIndepNumber_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (j : ℕ) (p : ProbDist V) :
    weightedIndepNumber G j p ≤ 1 := by
  obtain ⟨I, -, hI⟩ := exists_indepSet_eq_weightedIndepNumber G j p
  rw [← hI, ← sum_iidProbWeight p j]
  exact Finset.sum_le_univ_sum_of_nonneg fun x => iidProbWeight_nonneg p j x

theorem weightedIndepNumber_pos {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (j : ℕ) (p : ProbDist V) :
    0 < weightedIndepNumber G j p := by
  have hex : ∃ v : V, 0 < p.pmf v := by
    by_contra h
    push_neg at h
    have hsum : ∑ v : V, p.pmf v ≤ 0 := Finset.sum_nonpos fun v _ => h v
    linarith [p.sum_one]
  obtain ⟨v, hv⟩ := hex
  have hI : IsIndepSet (strongPower G j) {fun _ => v} := by
    intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst ha hb
    exact (strongPower G j).irrefl
  have hle := sum_le_weightedIndepNumber G j p hI
  simp only [Finset.sum_singleton, iidProbWeight, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hle
  exact lt_of_lt_of_le (pow_pos hv j) hle

/-- Supermultiplicativity: `A_j(G, p) * A_r(G, p) ≤ A_{j+r}(G, p)`. -/
theorem weightedIndepNumber_supermul {V : Type*} [Fintype V]
    (G : SimpleGraph V) (j r : ℕ) (p : ProbDist V) :
    weightedIndepNumber G j p * weightedIndepNumber G r p ≤
      weightedIndepNumber G (j + r) p := by
  classical
  obtain ⟨I, hI, hIsum⟩ := exists_indepSet_eq_weightedIndepNumber G j p
  obtain ⟨J, hJ, hJsum⟩ := exists_indepSet_eq_weightedIndepNumber G r p
  let f : (Fin j → V) × (Fin r → V) → (Fin (j + r) → V) := fun q => Fin.append q.1 q.2
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : a = a' := funext fun i => by simpa [f] using congrFun h (Fin.castAdd r i)
    have h2 : b = b' := funext fun i => by simpa [f] using congrFun h (Fin.natAdd j i)
    rw [h1, h2]
  have hIJ : IsIndepSet (strongPower G (j + r)) ((I ×ˢ J).image f) := by
    intro x hx y hy hadj
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨a', b'⟩, hab', rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_product] at hab hab'
    by_cases haa : a = a'
    · subst haa
      have hbb : b ≠ b' := fun h => hadj.1 (by rw [h])
      exact hJ b hab.2 b' hab'.2 ⟨hbb, fun i => by simpa [f] using hadj.2 (Fin.natAdd j i)⟩
    · exact hI a hab.1 a' hab'.1 ⟨haa, fun i => by simpa [f] using hadj.2 (Fin.castAdd r i)⟩
  have hweight : ∀ q : (Fin j → V) × (Fin r → V),
      iidProbWeight p (j + r) (f q) = iidProbWeight p j q.1 * iidProbWeight p r q.2 := by
    rintro ⟨a, b⟩
    simp only [iidProbWeight, f, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  calc weightedIndepNumber G j p * weightedIndepNumber G r p
      = (∑ a ∈ I, iidProbWeight p j a) * (∑ b ∈ J, iidProbWeight p r b) := by rw [hIsum, hJsum]
    _ = ∑ q ∈ I ×ˢ J, iidProbWeight p (j + r) (f q) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (hweight (a, b)).symm
    _ = ∑ x ∈ (I ×ˢ J).image f, iidProbWeight p (j + r) x :=
        (Finset.sum_image (fun a _ b _ h => hf h)).symm
    _ ≤ weightedIndepNumber G (j + r) p := sum_le_weightedIndepNumber G (j + r) p hIJ

theorem weightedIndepNumber_pow_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (j : ℕ) (p : ProbDist V) :
    ∀ k : ℕ, 0 < k → weightedIndepNumber G j p ^ k ≤ weightedIndepNumber G (k * j) p := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rw [pow_succ, Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_right (ih hkpos)
        (le_trans (by positivity) (sum_le_weightedIndepNumber G j p (I := ∅) (fun _ h => by simp at h)))).trans
        (weightedIndepNumber_supermul G (k * j) j p)

/-- Weighted Shannon capacity `Θ_G(p) := sup_{j ≥ 1} A_j(G, p)^{1/j}`. -/
noncomputable def weightedCapacity {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : ProbDist V) : ℝ :=
  sSup { r : ℝ | ∃ j : ℕ, 0 < j ∧ r = (weightedIndepNumber G j p) ^ ((1 : ℝ) / (j : ℝ)) }

theorem weightedCapacity_set_bddAbove {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : ProbDist V) :
    BddAbove { r : ℝ | ∃ j : ℕ, 0 < j ∧ r = (weightedIndepNumber G j p) ^ ((1 : ℝ) / (j : ℝ)) } := by
  refine ⟨1, ?_⟩
  rintro r ⟨j, hj, rfl⟩
  have h1 := weightedIndepNumber_le_one G j p
  have h0 : 0 ≤ weightedIndepNumber G j p :=
    (by simp : (0 : ℝ) = ∑ x ∈ (∅ : Finset (Fin j → V)), iidProbWeight p j x).trans_le
      (sum_le_weightedIndepNumber G j p (fun _ h => by simp at h))
  exact (Real.rpow_le_rpow h0 h1 (by positivity)).trans_eq (Real.one_rpow _)

theorem weightedCapacity_set_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : ProbDist V) :
    { r : ℝ | ∃ j : ℕ, 0 < j ∧ r = (weightedIndepNumber G j p) ^ ((1 : ℝ) / (j : ℝ)) }.Nonempty :=
  ⟨_, 1, one_pos, rfl⟩

theorem weightedIndepNumber_rpow_le_weightedCapacity {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : ProbDist V) {j : ℕ} (hj : 0 < j) :
    (weightedIndepNumber G j p) ^ ((1 : ℝ) / (j : ℝ)) ≤ weightedCapacity G p :=
  le_csSup (weightedCapacity_set_bddAbove G p) ⟨j, hj, rfl⟩

theorem weightedCapacity_pos {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (p : ProbDist V) : 0 < weightedCapacity G p := by
  have h1 := weightedIndepNumber_rpow_le_weightedCapacity G p one_pos
  simp only [Nat.cast_one, div_one, Real.rpow_one] at h1
  exact (weightedIndepNumber_pos G 1 p).trans_le h1

/-- Auxiliary cross-term `∑_{v : q_v > 0} q_v log₂ p_v`. -/
noncomputable def crossLogTerm {V : Type*} [Fintype V] (q p : ProbDist V) : ℝ :=
  ∑ v : V, if 0 < q.pmf v then q.pmf v * log2 (p.pmf v) else 0

theorem crossLogTerm_self {V : Type*} [Fintype V] (p : ProbDist V) :
    crossLogTerm p p = -shannonEntropy p := by
  unfold crossLogTerm shannonEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold negPLogP
  by_cases h : 0 < p.pmf v
  · simp [h, not_le.mpr h]
  · have h0 : p.pmf v = 0 := le_antisymm (not_lt.mp h) (p.nonneg v)
    simp [h, h0]

/-- Exact `iidProbWeight` on any sequence in `typeClass n q` with `supp(q) ⊆ supp(p)`. -/
private theorem iidProbWeight_eq_on_typeClass {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} {q p : ProbDist V} (hsupp : ∀ v, 0 < q.pmf v → 0 < p.pmf v)
    {x : Fin n → V} (hx : x ∈ typeClass n q) :
    iidProbWeight p n x = (2 : ℝ) ^ ((n : ℝ) * crossLogTerm q p) := by
  have hcnt : ∀ v : V, ((Finset.univ.filter fun i : Fin n => x i = v).card : ℝ) =
      (n : ℝ) * q.pmf v := by
    simpa [typeClass] using hx
  -- Every `x i` has `p.pmf (x i) > 0`
  have hpos : ∀ i : Fin n, 0 < p.pmf (x i) := by
    intro i
    apply hsupp (x i)
    have h1 : 0 < (Finset.univ.filter fun j : Fin n => x j = x i).card :=
      Finset.card_pos.mpr ⟨i, by simp⟩
    have h2 : (0 : ℝ) < (n : ℝ) * q.pmf (x i) := by
      rw [← hcnt (x i)]; exact_mod_cast h1
    by_contra hq
    push_neg at hq
    have hq0 : q.pmf (x i) = 0 := le_antisymm hq (q.nonneg _)
    simp [hq0] at h2
  have hprod_pos : 0 < iidProbWeight p n x := Finset.prod_pos fun i _ => hpos i
  -- Compare `Real.log` of both sides
  suffices hlog_eq : Real.log (iidProbWeight p n x) =
      Real.log ((2 : ℝ) ^ ((n : ℝ) * crossLogTerm q p)) by
    exact Real.log_injOn_pos hprod_pos (Real.rpow_pos_of_pos (by norm_num) _) hlog_eq
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  unfold iidProbWeight
  rw [Real.log_prod (fun i _ => (hpos i).ne')]
  -- Group `∑ i : Fin n, Real.log (p.pmf (x i))` by `v = x i`
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := x)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ v : V, ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = v),
      Real.log (p.pmf (x i)) =
      (if 0 < q.pmf v then (n : ℝ) * q.pmf v * Real.log (p.pmf v) else 0) := by
    intro v
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = v), Real.log (p.pmf (x i)) =
        ((Finset.univ.filter fun i : Fin n => x i = v).card : ℝ) * Real.log (p.pmf v) := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hcongr, hcnt v]
    split_ifs with hq
    · rfl
    · have hq0 : q.pmf v = 0 := le_antisymm (not_lt.mp hq) (q.nonneg v)
      simp [hq0]
  simp only [hfib, crossLogTerm, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · unfold log2
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog2]
  · ring

/-- **Variational upper bound (eq. (5), ≤ direction):**
If `C(G, q) + ∑_{q_v > 0} q_v log₂ p_v ≤ B` for all `q` with `supp(q) ⊆ supp(p)`,
then `log₂ Θ_G(p) ≤ B`. -/
theorem log2_weightedCapacity_le_of_variational {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hMS : MartonSimonyiInput V) (G : SimpleGraph V) (p : ProbDist V) {B : ℝ}
    (hB : ∀ q : ProbDist V, (∀ v, 0 < q.pmf v → 0 < p.pmf v) →
      hMS.probCap G q + crossLogTerm q p ≤ B) :
    log2 (weightedCapacity G p) ≤ B := by
  classical
  -- First show `A_n(G, p) ≤ (n + 1)^{|V|} * 2^{n * B}` for every `n ≥ 1`.
  have hAn : ∀ n : ℕ, 0 < n →
      weightedIndepNumber G n p ≤ ((n + 1 : ℝ) ^ Fintype.card V) * (2 : ℝ) ^ ((n : ℝ) * B) := by
    intro n hn
    obtain ⟨I, hI, hIsum⟩ := exists_indepSet_eq_weightedIndepNumber G n p
    rw [← hIsum]
    -- Map each `x ∈ I` to its count vector `cnt x : V → Fin (n + 1)`
    let cnt : (Fin n → V) → (V → Fin (n + 1)) := fun x v =>
      ⟨(Finset.univ.filter fun i : Fin n => x i = v).card,
        Nat.lt_succ_of_le (by
          simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => x i = v))⟩
    have hpart : ∑ τ : V → Fin (n + 1), ∑ x ∈ I.filter (fun x => cnt x = τ), iidProbWeight p n x =
        ∑ x ∈ I, iidProbWeight p n x :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [← hpart]
    have hfib_le : ∀ τ : V → Fin (n + 1),
        ∑ x ∈ I.filter (fun x => cnt x = τ), iidProbWeight p n x ≤ (2 : ℝ) ^ ((n : ℝ) * B) := by
      intro τ
      by_cases hempty : (I.filter fun x => cnt x = τ).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hempty
        have hx₀τ : cnt x₀ = τ := (Finset.mem_filter.mp hx₀).2
        -- Check whether `supp(τ) ⊆ supp(p)`
        by_cases hsupp_τ : ∀ v : V, 0 < (τ v).val → 0 < p.pmf v
        · -- Construct `q : ProbDist V` with `q.pmf v = (τ v).val / n`
          have hnR : (0 : ℝ) < n := by exact_mod_cast hn
          have hsum_τ : ∑ v : V, ((τ v).val : ℝ) = (n : ℝ) := by
            have hnat : ∑ v : V, (τ v).val = n := by
              rw [← hx₀τ]
              simpa [cnt] using (Finset.card_eq_sum_card_fiberwise
                (f := x₀) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
            exact_mod_cast hnat
          let q : ProbDist V :=
            { pmf := fun v => ((τ v).val : ℝ) / (n : ℝ)
              nonneg := fun v => by positivity
              sum_one := by rw [← Finset.sum_div, hsum_τ, div_self hnR.ne'] }
          have hsupp_q : ∀ v, 0 < q.pmf v → 0 < p.pmf v := by
            intro v hv
            apply hsupp_τ v
            have : (0 : ℝ) < ((τ v).val : ℝ) := (div_pos_iff_of_pos_right hnR).mp hv
            exact_mod_cast this
          have hsub : I.filter (fun x => cnt x = τ) ⊆ typeClass n q := by
            intro x hx
            have hxτ : cnt x = τ := (Finset.mem_filter.mp hx).2
            simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
            intro v
            have hv : (Finset.univ.filter fun i : Fin n => x i = v).card = (τ v).val := by
              simpa [cnt] using congrArg Fin.val (congrFun hxτ v)
            rw [hv]
            dsimp [q]
            field_simp [hnR.ne']
          have hTne : (typeClass n q).Nonempty := ⟨x₀, hsub hx₀⟩
          have hind : IsIndepSet (strongPower G n) (I.filter fun x => cnt x = τ) := by
            intro a ha b hb
            exact hI a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
          have hcard_le : (I.filter fun x => cnt x = τ).card ≤ typeClassIndepNumber G n q := by
            refine le_csSup ⟨Fintype.card (Fin n → V), ?_⟩
              ⟨I.filter fun x => cnt x = τ, hsub, hind, rfl⟩
            rintro m ⟨S, -, -, rfl⟩; exact Finset.card_le_univ S
          have hcard_pos : 0 < (I.filter fun x => cnt x = τ).card :=
            Finset.card_pos.mpr ⟨x₀, hx₀⟩
          have hα_pos : (0 : ℝ) < typeClassIndepNumber G n q :=
            by exact_mod_cast (lt_of_lt_of_le hcard_pos hcard_le)
          have hcap := hMS.type_upper G n q hn hTne
          have hα_le : (typeClassIndepNumber G n q : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * hMS.probCap G q) := by
            have hlog : log2 (typeClassIndepNumber G n q : ℝ) ≤ (n : ℝ) * hMS.probCap G q :=
              (div_le_iff₀ hnR).mp hcap |>.trans_eq (mul_comm _ _)
            have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
            have h2 : (2 : ℝ) ^ log2 (typeClassIndepNumber G n q : ℝ) =
                (typeClassIndepNumber G n q : ℝ) :=
              Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hα_pos
            rwa [h2] at hr
          have hwt : ∀ x ∈ I.filter (fun x => cnt x = τ),
              iidProbWeight p n x = (2 : ℝ) ^ ((n : ℝ) * crossLogTerm q p) :=
            fun x hx => iidProbWeight_eq_on_typeClass hsupp_q (hsub hx)
          calc ∑ x ∈ I.filter (fun x => cnt x = τ), iidProbWeight p n x
              = ((I.filter fun x => cnt x = τ).card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * crossLogTerm q p) := by
                rw [Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (typeClassIndepNumber G n q : ℝ) * (2 : ℝ) ^ ((n : ℝ) * crossLogTerm q p) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
            _ ≤ (2 : ℝ) ^ ((n : ℝ) * hMS.probCap G q) * (2 : ℝ) ^ ((n : ℝ) * crossLogTerm q p) :=
                mul_le_mul_of_nonneg_right hα_le (by positivity)
            _ = (2 : ℝ) ^ ((n : ℝ) * (hMS.probCap G q + crossLogTerm q p)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← mul_add]
            _ ≤ (2 : ℝ) ^ ((n : ℝ) * B) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                  (mul_le_mul_of_nonneg_left (hB q hsupp_q) hnR.le)
        · -- Some `v` has `(τ v).val > 0` and `p.pmf v = 0`, so every `x` in this fiber has weight `0`
          push_neg at hsupp_τ
          obtain ⟨v, hv_pos, hpv⟩ := hsupp_τ
          have hpv0 : p.pmf v = 0 := le_antisymm hpv (p.nonneg v)
          have hzero : ∀ x ∈ I.filter (fun x => cnt x = τ), iidProbWeight p n x = 0 := by
            intro x hx
            have hxτ : cnt x = τ := (Finset.mem_filter.mp hx).2
            have hcard : 0 < (Finset.univ.filter fun i : Fin n => x i = v).card := by
              have : (Finset.univ.filter fun i : Fin n => x i = v).card = (τ v).val := by
                simpa [cnt] using congrArg Fin.val (congrFun hxτ v)
              omega
            obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
            have hxi : x i = v := (Finset.mem_filter.mp hi).2
            unfold iidProbWeight
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hxi, hpv0])
          rw [Finset.sum_eq_zero hzero]
          positivity
      · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]
        positivity
    calc ∑ τ : V → Fin (n + 1), ∑ x ∈ I.filter (fun x => cnt x = τ), iidProbWeight p n x
        ≤ ∑ _τ : V → Fin (n + 1), (2 : ℝ) ^ ((n : ℝ) * B) :=
          Finset.sum_le_sum fun τ _ => hfib_le τ
      _ = ((n + 1 : ℝ) ^ Fintype.card V) * (2 : ℝ) ^ ((n : ℝ) * B) := by
          simp [Fintype.card_fun, Nat.cast_pow]
  -- Deduce `Θ_G(p) ≤ 2^B` by taking `k`-th powers via supermultiplicativity and letting `k → ∞`
  have hΘ_le : weightedCapacity G p ≤ (2 : ℝ) ^ B := by
    refine csSup_le (weightedCapacity_set_nonempty G p) ?_
    rintro _ ⟨j, hj, rfl⟩
    by_contra hgt
    push_neg at hgt
    set r := (weightedIndepNumber G j p) ^ ((1 : ℝ) / (j : ℝ))
    have hApos : 0 < weightedIndepNumber G j p := weightedIndepNumber_pos G j p
    have hrpos : 0 < r := Real.rpow_pos_of_pos hApos _
    have h2Bpos : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) _
    have hlog_gt : B < log2 r := by
      have h1 : Real.log ((2 : ℝ) ^ B) < Real.log r := Real.log_lt_log h2Bpos hgt
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
      unfold log2
      exact (lt_div_iff₀ (Real.log_pos one_lt_two)).mpr h1
    set ε := log2 r - B
    have hε : 0 < ε := by linarith
    -- For every `k ≥ 1`, `r^{k*j} = A_j^k ≤ A_{kj} ≤ (kj + 1)^{|V|} * 2^{kj B}`
    -- Taking `log2` and dividing by `k*j`: `log2 r ≤ |V| * log2(kj + 1) / (kj) + B`.
    -- Choose `k` large enough that `|V| * log2(kj + 1) / (kj) < ε` using `log(x) ≤ √x`? Even simpler:
    -- `log(n + 1) ≤ 2 * √(n + 1)`? Even simpler: `log(1 + u) ≤ u` applied to `u = (n + 1)^(1/2)`!
    -- Actually `Real.log x ≤ x` gives nothing for `log(x)/x`, use `Real.log (√x) ≤ √x`, so
    -- `log x = 2 * log (√x) ≤ 2 * √x`, hence `log x / x ≤ 2 / √x`!
    set d := (Fintype.card V : ℝ)
    -- Pick `k` such that `2 * d / (Real.log 2 * √(k * j)) < ε` (and `k ≥ 1`).
    let M : ℕ := Nat.ceil ((4 * d / (Real.log 2 * ε)) ^ 2) + 2
    have hMpos : 0 < M := by omega
    have hkj_pos : 0 < M * j := Nat.mul_pos hMpos hj
    have hkjR : (0 : ℝ) < (M * j : ℕ) := by exact_mod_cast hkj_pos
    have hpow : r ^ (M * j) ≤ ((M * j + 1 : ℝ) ^ Fintype.card V) * (2 : ℝ) ^ (((M * j : ℕ) : ℝ) * B) := by
      have hrj : r ^ j = weightedIndepNumber G j p := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le, one_div_mul_cancel (by positivity),
          Real.rpow_one]
      calc r ^ (M * j) = (r ^ j) ^ M := by rw [mul_comm, pow_mul]
        _ = weightedIndepNumber G j p ^ M := by rw [hrj]
        _ ≤ weightedIndepNumber G (M * j) p := weightedIndepNumber_pow_le G j p M hMpos
        _ ≤ (((M * j : ℕ) + 1 : ℝ) ^ Fintype.card V) * (2 : ℝ) ^ (((M * j : ℕ) : ℝ) * B) :=
            hAn (M * j) hkj_pos
        _ = ((M * j + 1 : ℝ) ^ Fintype.card V) * (2 : ℝ) ^ (((M * j : ℕ) : ℝ) * B) := by
            push_cast; rfl
    have hlog := Real.log_le_log (pow_pos hrpos _) hpow
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    -- `Real.log (M * j + 1) ≤ 2 * Real.sqrt (M * j + 1)`
    have hlog_sq : Real.log ((M * j : ℝ) + 1) ≤ 2 * Real.sqrt ((M * j : ℝ) + 1) := by
      have hpos1 : 0 < Real.sqrt ((M * j : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      have h1 := Real.log_le_sub_one_of_pos hpos1
      have h2 : Real.log ((M * j : ℝ) + 1) = 2 * Real.log (Real.sqrt ((M * j : ℝ) + 1)) := by
        conv_lhs => rw [← Real.sq_sqrt (show (0 : ℝ) ≤ (M * j : ℝ) + 1 by positivity)]
        rw [Real.log_pow]; norm_num
      linarith
    -- Since `M ≥ (4 * d / (log 2 * ε))^2 + 2` and `j ≥ 1`, `M * j + 1 ≤ 2 * M * j`,
    -- so `2 * d * √(M*j + 1) ≤ 4 * d * √(M*j) < (log 2 * ε) * (M*j)`.
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hε2 : 0 < Real.log 2 * ε := mul_pos hlog2_pos hε
    have hMj_ge : (4 * d / (Real.log 2 * ε)) ^ 2 + 1 < (M * j : ℝ) := by
      have hMge : (4 * d / (Real.log 2 * ε)) ^ 2 + 2 ≤ (M : ℝ) := by
        dsimp [M]; push_cast
        linarith [Nat.le_ceil ((4 * d / (Real.log 2 * ε)) ^ 2)]
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      nlinarith
    have hMj1 : (M * j : ℝ) + 1 ≤ 2 * (M * j : ℝ) := by
      have : (1 : ℝ) ≤ (M * j : ℝ) := by exact_mod_cast hkj_pos
      linarith
    have hsq_le : Real.sqrt ((M * j : ℝ) + 1) ≤ 2 * Real.sqrt (M * j : ℝ) := by
      have : Real.sqrt ((M * j : ℝ) + 1) ^ 2 ≤ (2 * Real.sqrt (M * j : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      nlinarith [Real.sqrt_nonneg ((M * j : ℝ) + 1), Real.sqrt_nonneg (M * j : ℝ)]
    have h4d_lt : 4 * d / (Real.log 2 * ε) < Real.sqrt (M * j : ℝ) := by
      have hnn : 0 ≤ 4 * d / (Real.log 2 * ε) := by positivity
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ M * j by positivity), Real.sqrt_nonneg (M * j : ℝ)]
    have h4d_mul : 4 * d < (Real.log 2 * ε) * Real.sqrt (M * j : ℝ) :=
      ((div_lt_iff₀ hε2).mp h4d_lt).trans_eq (mul_comm _ _)
    have hsq_pos : 0 < Real.sqrt (M * j : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hsq_lt : 2 * d * Real.sqrt ((M * j : ℝ) + 1) < (Real.log 2 * ε) * (M * j : ℝ) := by
      have h1 : 2 * d * Real.sqrt ((M * j : ℝ) + 1) ≤ 4 * d * Real.sqrt (M * j : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ d by positivity]
      have h2 : 4 * d * Real.sqrt (M * j : ℝ) < (Real.log 2 * ε) * Real.sqrt (M * j : ℝ) ^ 2 := by
        rw [sq]; nlinarith
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith
    have hd_log : d * Real.log ((M * j : ℝ) + 1) < (Real.log 2 * ε) * (M * j : ℝ) := by
      have : d * Real.log ((M * j : ℝ) + 1) ≤ 2 * d * Real.sqrt ((M * j : ℝ) + 1) := by
        nlinarith [show (0 : ℝ) ≤ d by positivity]
      linarith
    have hlogr : Real.log r = (B + ε) * Real.log 2 := by
      dsimp [ε]; unfold log2
      field_simp [hlog2_pos.ne']; ring
    push_cast at hlog
    rw [hlogr] at hlog
    have hd_eq : (Fintype.card V : ℝ) = d := rfl
    rw [hd_eq] at hlog
    nlinarith
  -- Convert `Θ_G(p) ≤ 2^B` to `log2 (Θ_G(p)) ≤ B`
  have hlog2 := Real.log_le_log (weightedCapacity_pos G p) hΘ_le
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog2
  unfold log2
  exact (div_le_iff₀ (Real.log_pos one_lt_two)).mpr hlog2

/-- **Variational lower bound (eq. (5), ≥ direction):**
For every `q : ProbDist V` with `supp(q) ⊆ supp(p)`,
`C(G, q) + ∑_{q_v > 0} q_v log₂ p_v ≤ log₂ Θ_G(p)`. -/
theorem variational_le_log2_weightedCapacity {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hMS : MartonSimonyiInput V) (G : SimpleGraph V) (p q : ProbDist V)
    (hsupp : ∀ v, 0 < q.pmf v → 0 < p.pmf v) :
    hMS.probCap G q + crossLogTerm q p ≤ log2 (weightedCapacity G p) := by
  classical
  -- Prove for every `ε > 0` that `C(G, q) + crossLogTerm q p - ε ≤ log2 (Θ_G(p))`.
  suffices h : ∀ ε > 0, hMS.probCap G q + crossLogTerm q p - ε ≤ log2 (weightedCapacity G p) by
    by_contra hlt; push Not at hlt
    have := h ((hMS.probCap G q + crossLogTerm q p - log2 (weightedCapacity G p)) / 2) (by linarith)
    linarith
  intro ε hε
  -- Find a vertex `v₀` in `supp(q)` (exists since `∑ q.pmf v = 1`).
  have hv₀_ex : ∃ v₀ : V, 0 < q.pmf v₀ := by
    by_contra h; push Not at h
    have : ∑ v : V, q.pmf v ≤ 0 := Finset.sum_nonpos fun v _ => h v
    linarith [q.sum_one]
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  -- Continuity of `C(G, ·)` at `q` with tolerance `ε / 3`
  obtain ⟨δ₁, hδ₁, hcontC⟩ := hMS.continuous G q (ε / 3) (by linarith)
  -- Uniform bound `M ≥ |log₂ p_v|` on `supp(q)`
  let S : Finset V := Finset.univ.filter fun v => 0 < q.pmf v
  let M : ℝ := 1 + ∑ v ∈ S, |log2 (p.pmf v)|
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ v ∈ S, |log2 (p.pmf v)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hMge : ∀ v ∈ S, |log2 (p.pmf v)| ≤ M := by
    intro v hv
    have h1 : |log2 (p.pmf v)| ≤ ∑ w ∈ S, |log2 (p.pmf w)| :=
      Finset.single_le_sum (f := fun w => |log2 (p.pmf w)|) (fun _ _ => abs_nonneg _) hv
    linarith
  -- Choose `d : ℕ` large enough that `|V| / d < min δ₁ (ε / (3 * (|V| + 1) * M))`
  let nV : ℕ := Fintype.card V
  have hnVpos : 0 < nV := Fintype.card_pos
  set δ := min δ₁ (ε / (3 * (nV : ℝ) * M))
  have hδpos : 0 < δ := lt_min hδ₁ (by positivity)
  let d : ℕ := Nat.ceil ((nV : ℝ) / δ) + 1
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hnV_div_d : (nV : ℝ) / (d : ℝ) < δ := by
    rw [div_lt_iff₀ hdR]
    have h1 : (nV : ℝ) / δ < (d : ℝ) := by
      dsimp [d]; push_cast; linarith [Nat.le_ceil ((nV : ℝ) / δ)]
    have h2 := (div_lt_iff₀ hδpos).mp h1
    linarith
  -- Construct rational approximation `q'` with denominator `d` and `supp(q') ⊆ supp(q)`
  let base (v : V) : ℕ := if v ∈ S then Nat.floor ((d : ℝ) * q.pmf v) else 0
  have hbase_le : ∑ v : V, base v ≤ d := by
    have h1 : (∑ v : V, (base v : ℝ)) ≤ (d : ℝ) := by
      calc ∑ v : V, (base v : ℝ)
          ≤ ∑ v : V, (d : ℝ) * q.pmf v := by
            refine Finset.sum_le_sum fun v _ => ?_
            dsimp [base]
            split_ifs
            · exact Nat.floor_le (mul_nonneg hdR.le (q.nonneg v))
            · simp [mul_nonneg hdR.le (q.nonneg v)]
        _ = (d : ℝ) * ∑ v : V, q.pmf v := by rw [← Finset.mul_sum]
        _ = (d : ℝ) := by rw [q.sum_one, mul_one]
    exact_mod_cast h1
  let rem : ℕ := d - ∑ v : V, base v
  have hrem_lt : (rem : ℝ) ≤ (nV : ℝ) := by
    have hsum_gt : (d : ℝ) - (nV : ℝ) ≤ ∑ v : V, (base v : ℝ) := by
      have h1 : ∀ v : V, (d : ℝ) * q.pmf v - 1 ≤ (base v : ℝ) := by
        intro v
        dsimp [base]
        split_ifs with hv
        · linarith [Nat.lt_floor_add_one ((d : ℝ) * q.pmf v)]
        · have hq0 : q.pmf v = 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
            exact le_antisymm hv (q.nonneg v)
          simp [hq0]
      calc (d : ℝ) - (nV : ℝ) = ∑ v : V, ((d : ℝ) * q.pmf v - 1) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, q.sum_one, mul_one]
              simp [nV]
        _ ≤ ∑ v : V, (base v : ℝ) := Finset.sum_le_sum fun v _ => h1 v
    have hrem_eq : (rem : ℝ) = (d : ℝ) - ∑ v : V, (base v : ℝ) := by
      dsimp [rem]
      rw [Nat.cast_sub hbase_le, Nat.cast_sum]
    linarith
  let cnt (v : V) : ℕ := base v + if v = v₀ then rem else 0
  have hcnt_sum : ∑ v : V, cnt v = d := by
    simp only [cnt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega
  let q' : ProbDist V :=
    { pmf := fun v => (cnt v : ℝ) / (d : ℝ)
      nonneg := fun v => by positivity
      sum_one := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hcnt_sum, div_self hdR.ne'] }
  have hsupp_q' : ∀ v, 0 < q'.pmf v → v ∈ S := by
    intro v hv
    by_contra hnot
    have hvne : v ≠ v₀ := fun heq => hnot (by simp [S, heq, hv₀])
    have h0 : cnt v = 0 := by simp [cnt, base, hnot, hvne]
    simp [q', h0] at hv
  have hsupp_q'p : ∀ v, 0 < q'.pmf v → 0 < p.pmf v :=
    fun v hv => hsupp v (Finset.mem_filter.mp (hsupp_q' v hv)).2
  -- Show `|q'.pmf v - q.pmf v| < δ` for every `v`
  have hdiff : ∀ v : V, |q'.pmf v - q.pmf v| < δ := by
    intro v
    have habs : |(cnt v : ℝ) - (d : ℝ) * q.pmf v| ≤ (nV : ℝ) := by
      by_cases hv : v ∈ S
      · have hfl1 : (base v : ℝ) ≤ (d : ℝ) * q.pmf v := by
          simp only [base, hv, ite_true]
          exact Nat.floor_le (mul_nonneg hdR.le (q.nonneg v))
        have hfl2 : (d : ℝ) * q.pmf v - 1 < (base v : ℝ) := by
          simp only [base, hv, ite_true]
          linarith [Nat.lt_floor_add_one ((d : ℝ) * q.pmf v)]
        have hnV1 : (1 : ℝ) ≤ (nV : ℝ) := by exact_mod_cast hnVpos
        by_cases heq : v = v₀
        · subst heq
          simp only [cnt, ite_true, Nat.cast_add]
          rw [abs_le]; constructor <;> linarith [hrem_lt, Nat.cast_nonneg (α := ℝ) rem]
        · simp only [cnt, heq, ite_false, add_zero]
          rw [abs_le]; constructor <;> linarith
      · have hvne : v ≠ v₀ := fun heq => hv (by simp [S, heq, hv₀])
        have hq0 : q.pmf v = 0 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
          exact le_antisymm hv (q.nonneg v)
        simp only [cnt, base, hv, hvne, ite_false, add_zero, Nat.cast_zero, hq0, mul_zero, sub_self,
          abs_zero]
        positivity
    have hdiv : |q'.pmf v - q.pmf v| = |(cnt v : ℝ) - (d : ℝ) * q.pmf v| / (d : ℝ) := by
      dsimp [q']
      rw [show (cnt v : ℝ) / (d : ℝ) - q.pmf v = ((cnt v : ℝ) - (d : ℝ) * q.pmf v) / (d : ℝ) by
            field_simp [hdR.ne'], abs_div, abs_of_pos hdR]
    rw [hdiv]
    calc |(cnt v : ℝ) - (d : ℝ) * q.pmf v| / (d : ℝ)
        ≤ (nV : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right habs hdR.le
      _ < δ := hnV_div_d
  -- `|C(G, q') - C(G, q)| < ε / 3`
  have hCdiff : |hMS.probCap G q' - hMS.probCap G q| < ε / 3 :=
    hcontC q' fun v => (hdiff v).trans_le (min_le_left _ _)
  -- `|crossLogTerm q' p - crossLogTerm q p| ≤ ε / 3`
  have hLdiff : |crossLogTerm q' p - crossLogTerm q p| ≤ ε / 3 := by
    have hrew : crossLogTerm q' p - crossLogTerm q p =
        ∑ v ∈ S, (q'.pmf v - q.pmf v) * log2 (p.pmf v) := by
      unfold crossLogTerm
      rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hqv : 0 < q.pmf v := (Finset.mem_filter.mp hv).2
        simp only [hqv, ite_true]
        split_ifs with hq'v
        · ring
        · have hq'0 : q'.pmf v = 0 := le_antisymm (not_lt.mp hq'v) (q'.nonneg v)
          simp [hq'0]
      · intro v _ hv
        have hq0 : ¬ 0 < q.pmf v := fun h => hv (by simp [S, h])
        have hq'0 : ¬ 0 < q'.pmf v := fun h => hv (hsupp_q' v h)
        simp [hq0, hq'0]
    rw [hrew]
    calc |∑ v ∈ S, (q'.pmf v - q.pmf v) * log2 (p.pmf v)|
        ≤ ∑ v ∈ S, |(q'.pmf v - q.pmf v) * log2 (p.pmf v)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ S, |q'.pmf v - q.pmf v| * |log2 (p.pmf v)| := by
            simp only [abs_mul]
      _ ≤ ∑ _v ∈ S, (ε / (3 * (nV : ℝ) * M)) * M := by
            refine Finset.sum_le_sum fun v hv => mul_le_mul
              ((hdiff v).le.trans (min_le_right _ _)) (hMge v hv) (abs_nonneg _) (by positivity)
      _ = (S.card : ℝ) * (ε / (3 * (nV : ℝ) * M) * M) := by simp
      _ ≤ (nV : ℝ) * (ε / (3 * (nV : ℝ) * M) * M) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ S)
      _ = ε / 3 := by field_simp [hMpos.ne', (show (nV : ℝ) ≠ 0 by positivity)]
  -- Show `(typeClass d q').Nonempty` by building an explicit sequence `x : Fin d → V` with counts `cnt v`
  have hTne : (typeClass d q').Nonempty := by
    -- Bijection `Σ v : V, Fin (cnt v) ≃ Fin d`
    have hcard : Fintype.card (Σ v : V, Fin (cnt v)) = d := by
      simp [Fintype.card_sigma, hcnt_sum]
    let e : (Σ v : V, Fin (cnt v)) ≃ Fin d := Fintype.equivFinOfCardEq hcard
    let x : Fin d → V := fun i => (e.symm i).1
    refine ⟨x, ?_⟩
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v
    have hfib : (Finset.univ.filter fun i : Fin d => x i = v).card = cnt v := by
      let f : Fin (cnt v) → Fin d := fun j => e ⟨v, j⟩
      have hf : Function.Injective f := fun a b hab => by
        have h1 := e.injective hab
        exact eq_of_heq (Sigma.mk.inj h1).2
      have himg : Finset.univ.image f = Finset.univ.filter (fun i : Fin d => x i = v) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f, x]
        constructor
        · rintro ⟨j, rfl⟩; simp
        · intro hi
          cases h : e.symm i with
          | mk w j =>
            simp only [h] at hi
            subst hi
            exact ⟨j, by rw [← h, Equiv.apply_symm_apply]⟩
      rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_fin]
    rw [hfib]
    dsimp [q']
    field_simp [hdR.ne']
  -- Apply `hMS.type_lower` at `q'` with tolerance `ε / 3`
  obtain ⟨k, hkpos, hkbound⟩ := hMS.type_lower G d q' hdpos hTne (ε / 3) (by linarith)
  have hkd_pos : 0 < k * d := Nat.mul_pos hkpos hdpos
  have hkdR : (0 : ℝ) < (k * d : ℕ) := by exact_mod_cast hkd_pos
  -- Show `typeClassIndepNumber G (k*d) q' > 0` (since `T_{kd}(q')` is nonempty via repeating `x` `k` times)
  have hTkd_ne : (typeClass (k * d) q').Nonempty := by
    obtain ⟨x, hx⟩ := hTne
    let y : Fin (k * d) → V := fun i => x ⟨i.val % d, Nat.mod_lt _ hdpos⟩
    refine ⟨y, ?_⟩
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v
    have hx_cnt : ((Finset.univ.filter fun j : Fin d => x j = v).card : ℝ) = (d : ℝ) * q'.pmf v := by
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx v
    -- Partition `Fin (k * d)` via `finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d)`
    have hcard_eq : (Finset.univ.filter fun i : Fin (k * d) => y i = v).card =
        k * (Finset.univ.filter fun j : Fin d => x j = v).card := by
      have h1 : (Finset.univ.filter fun i : Fin (k * d) => y i = v).card =
          (Finset.univ.filter fun p : Fin k × Fin d => x p.2 = v).card := by
        refine Finset.card_bij (fun i _ => (⟨i.val / d, Nat.div_lt_of_lt_mul (by
            have := i.isLt; nlinarith)⟩,
            ⟨i.val % d, Nat.mod_lt _ hdpos⟩)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hi ⊢
          exact hi
        · intro a _ b _ hab
          have h1 := congrArg (fun p : Fin k × Fin d => p.1.val) hab
          have h2 := congrArg (fun p : Fin k × Fin d => p.2.val) hab
          dsimp at h1 h2
          exact Fin.ext (by
            rw [← Nat.div_add_mod a.val d, ← Nat.div_add_mod b.val d, h1, h2])
        · rintro ⟨a, b⟩ hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
          refine ⟨⟨a.val * d + b.val, by
            have ha : a.val + 1 ≤ k := a.isLt
            have hb : b.val < d := b.isLt
            nlinarith⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
            have hmod : (a.val * d + b.val) % d = b.val := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
            have hfin : (⟨(a.val * d + b.val) % d, Nat.mod_lt _ hdpos⟩ : Fin d) = b := Fin.ext hmod
            rwa [hfin]
          · ext
            · dsimp
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hdpos,
                Nat.div_eq_of_lt b.isLt, zero_add]
            · dsimp
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
      rw [h1]
      have hprod : Finset.univ.filter (fun p : Fin k × Fin d => x p.2 = v) =
          (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ.filter fun j : Fin d => x j = v) := by
        ext ⟨a, b⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hcard_eq, Nat.cast_mul, hx_cnt, Nat.cast_mul]
    ring
  -- Attainment of `typeClassIndepNumber G (k * d) q'`
  have hmem : typeClassIndepNumber G (k * d) q' ∈
      { m : ℕ | ∃ S : Finset (Fin (k * d) → V),
        S ⊆ typeClass (k * d) q' ∧ IsIndepSet (strongPower G (k * d)) S ∧ S.card = m } := by
    apply Nat.sSup_mem
    · exact ⟨0, ∅, Finset.empty_subset _, fun _ h => by simp at h, rfl⟩
    · refine ⟨Fintype.card (Fin (k * d) → V), ?_⟩
      rintro m ⟨S, -, -, rfl⟩; exact Finset.card_le_univ S
  obtain ⟨Sopt, hSsub, hSind, hScard⟩ := hmem
  have hSpos : 0 < Sopt.card := by
    obtain ⟨y, hy⟩ := hTkd_ne
    have h1 : 1 ≤ typeClassIndepNumber G (k * d) q' :=
      le_csSup ⟨Fintype.card (Fin (k * d) → V), by rintro m ⟨S, -, -, rfl⟩; exact Finset.card_le_univ S⟩
        ⟨{y}, Finset.singleton_subset_iff.mpr hy, fun a ha b hb => by
          simp only [Finset.mem_singleton] at ha hb; subst ha hb; exact (strongPower G (k * d)).irrefl, rfl⟩
    omega
  -- Compare `A_{kd}(G, p)` with `|Sopt| * 2^{kd * crossLogTerm q' p}`
  have hAle : (Sopt.card : ℝ) * (2 : ℝ) ^ (((k * d : ℕ) : ℝ) * crossLogTerm q' p) ≤
      weightedIndepNumber G (k * d) p := by
    have hwt : ∀ x ∈ Sopt, iidProbWeight p (k * d) x =
        (2 : ℝ) ^ (((k * d : ℕ) : ℝ) * crossLogTerm q' p) :=
      fun x hx => iidProbWeight_eq_on_typeClass hsupp_q'p (hSsub hx)
    calc (Sopt.card : ℝ) * (2 : ℝ) ^ (((k * d : ℕ) : ℝ) * crossLogTerm q' p)
        = ∑ x ∈ Sopt, iidProbWeight p (k * d) x := by
          rw [Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul]
      _ ≤ weightedIndepNumber G (k * d) p := sum_le_weightedIndepNumber G (k * d) p hSind
  have hΘge := weightedIndepNumber_rpow_le_weightedCapacity G p hkd_pos
  have hlogΘ : log2 (weightedIndepNumber G (k * d) p) / ((k * d : ℕ) : ℝ) ≤
      log2 (weightedCapacity G p) := by
    have h1 : log2 ((weightedIndepNumber G (k * d) p) ^ ((1 : ℝ) / ((k * d : ℕ) : ℝ))) ≤
        log2 (weightedCapacity G p) :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (Real.rpow_pos_of_pos (weightedIndepNumber_pos G (k * d) p) _) hΘge)
        (Real.log_pos one_lt_two).le
    refine le_trans ?_ h1
    unfold log2
    rw [Real.log_rpow (weightedIndepNumber_pos G (k * d) p)]
    ring_nf; rfl
  have hlogA : log2 (Sopt.card : ℝ) / ((k * d : ℕ) : ℝ) + crossLogTerm q' p ≤
      log2 (weightedIndepNumber G (k * d) p) / ((k * d : ℕ) : ℝ) := by
    have h1 : log2 ((Sopt.card : ℝ) * (2 : ℝ) ^ (((k * d : ℕ) : ℝ) * crossLogTerm q' p)) ≤
        log2 (weightedIndepNumber G (k * d) p) :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (mul_pos (by exact_mod_cast hSpos) (by positivity)) hAle)
        (Real.log_pos one_lt_two).le
    have h2 : log2 ((Sopt.card : ℝ) * (2 : ℝ) ^ (((k * d : ℕ) : ℝ) * crossLogTerm q' p)) =
        log2 (Sopt.card : ℝ) + ((k * d : ℕ) : ℝ) * crossLogTerm q' p := by
      unfold log2
      rw [Real.log_mul (by exact_mod_cast hSpos.ne') (by positivity),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hlog2]
    rw [h2] at h1
    have h3 := div_le_div_of_nonneg_right h1 hkdR.le
    rw [add_div, mul_div_cancel_left₀ _ hkdR.ne'] at h3
    exact h3
  rw [hScard] at hlogA
  have hC1 : hMS.probCap G q - ε / 3 ≤ hMS.probCap G q' := by linarith [(abs_lt.mp hCdiff).1]
  have hL1 : crossLogTerm q p - ε / 3 ≤ crossLogTerm q' p := by linarith [(abs_le.mp hLdiff).1]
  linarith

/-- **Proposition 1 (Weighted-Capacity Duality):**
For every nonempty finite graph `G = (V, E)`,
`χ_∞(G) = sup_{p ∈ Δ(V)} 1 / Θ_G(p)`. -/
theorem chiInf_eq_weightedCapacity_dual {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hMS : MartonSimonyiInput V) (G : SimpleGraph V) :
    chiInf G = sSup { r : ℝ | ∃ p : ProbDist V, r = 1 / weightedCapacity G p } := by
  -- Direction 1: for every `p`, `1 / Θ_G(p) ≤ χ_∞(G)`
  have hle : ∀ p : ProbDist V, 1 / weightedCapacity G p ≤ chiInf G := by
    intro p
    have hvar := variational_le_log2_weightedCapacity hMS G p p (fun _ h => h)
    rw [crossLogTerm_self] at hvar
    have hsim := hMS.simonyi_upper G p
    have hlog : -witsenhausenRate G ≤ log2 (weightedCapacity G p) := by linarith
    have hΘpos := weightedCapacity_pos G p
    have h1 : (2 : ℝ) ^ (-witsenhausenRate G) ≤ weightedCapacity G p := by
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
      have h3 : (2 : ℝ) ^ log2 (weightedCapacity G p) = weightedCapacity G p :=
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hΘpos
      rwa [h3] at h2
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    change (chiInf G)⁻¹ ≤ weightedCapacity G p at h1
    rw [one_div]
    exact (inv_le_comm₀ (chiInf_pos G) hΘpos).mp h1
  -- Direction 2: there exists `p` attaining `chiInf G ≤ 1 / Θ_G(p)`
  obtain ⟨p, hp_att⟩ := hMS.simonyi_attained G
  have hge : chiInf G ≤ 1 / weightedCapacity G p := by
    -- Show `log₂ Θ_G(p) ≤ -R₀(G)` via `log2_weightedCapacity_le_of_variational`
    have hlog_le : log2 (weightedCapacity G p) ≤ -witsenhausenRate G := by
      refine log2_weightedCapacity_le_of_variational hMS G p fun q hsupp => ?_
      -- Show `C(G, q) + crossLogTerm q p ≤ C(G, p) - H(p) = -R₀(G)`
      -- i.e. `C(G, q) - C(G, p) ≤ -(H(p) + crossLogTerm q p)`
      -- For small `t > 0`, `p_t := p - t * (q - p)` lies in `Δ(supp(p))`.
      let S : Finset V := Finset.univ.filter fun v => 0 < p.pmf v
      have hSne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 : ∑ v : V, p.pmf v = 0 := Finset.sum_eq_zero fun v _ => by
          have : v ∉ S := by simp [h]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact le_antisymm this (p.nonneg v)
        linarith [p.sum_one]
      obtain ⟨v_min, hv_minS, hv_min⟩ := Finset.exists_min_image S p.pmf hSne
      set m := p.pmf v_min
      have hmpos : 0 < m := (Finset.mem_filter.mp hv_minS).2
      -- For every `0 < t < m / 2`, `p_t(v) = p_v - t(q_v - p_v) > 0` on `S` and `= 0` off `S`
      have ht_bound : ∀ t : ℝ, 0 < t → t < m / 2 →
          hMS.probCap G q - hMS.probCap G p ≤
            -(shannonEntropy p + crossLogTerm q p) +
              t * ((1 / Real.log 2) * ∑ v ∈ S, (q.pmf v - p.pmf v) ^ 2 / p.pmf v) := by
        intro t ht htm
        have hpt_pos : ∀ v ∈ S, 0 < p.pmf v - t * (q.pmf v - p.pmf v) := by
          intro v hv
          have h1 : m ≤ p.pmf v := hv_min v hv
          have hqle : q.pmf v ≤ 1 := by
            rw [← q.sum_one]
            exact Finset.single_le_sum (fun w _ => q.nonneg w) (Finset.mem_univ v)
          nlinarith [p.nonneg v]
        have hpt_zero : ∀ v, v ∉ S → p.pmf v - t * (q.pmf v - p.pmf v) = 0 := by
          intro v hv
          have hp0 : p.pmf v = 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
            exact le_antisymm hv (p.nonneg v)
          have hq0 : q.pmf v = 0 := by
            by_contra hne
            have hqpos : 0 < q.pmf v := lt_of_le_of_ne (q.nonneg v) (Ne.symm hne)
            exact absurd (hsupp v hqpos) (by linarith)
          simp [hp0, hq0]
        let pt : ProbDist V :=
          { pmf := fun v => p.pmf v - t * (q.pmf v - p.pmf v)
            nonneg := fun v => by
              by_cases hv : v ∈ S
              · exact (hpt_pos v hv).le
              · rw [hpt_zero v hv]
            sum_one := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one, q.sum_one]
              ring }
        -- `p = (1 / (1 + t)) * pt + (t / (1 + t)) * q`
        have hcomb : ∀ v : V, p.pmf v = (1 - t / (1 + t)) * pt.pmf v + (t / (1 + t)) * q.pmf v := by
          intro v; dsimp [pt]; field_simp [(show (0 : ℝ) < 1 + t by linarith).ne']; ring
        have hconc := hMS.concave G pt q p (t / (1 + t)) (by positivity)
          (by rw [div_le_one (by linarith)]; linarith) hcomb
        have hCstep : t * (hMS.probCap G q - hMS.probCap G p) ≤ hMS.probCap G p - hMS.probCap G pt := by
          have h1 : (1 - t / (1 + t)) * hMS.probCap G pt + (t / (1 + t)) * hMS.probCap G q ≤
              hMS.probCap G p := hconc
          have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + t by linarith)
          have h3 : (1 + t) * ((1 - t / (1 + t)) * hMS.probCap G pt + (t / (1 + t)) * hMS.probCap G q) =
              hMS.probCap G pt + t * hMS.probCap G q := by
            field_simp [(show (0 : ℝ) < 1 + t by linarith).ne']; ring
          linarith
        have hHstep : hMS.probCap G p - hMS.probCap G pt ≤ shannonEntropy p - shannonEntropy pt := by
          have h1 := hMS.simonyi_upper G pt
          linarith [hp_att]
        -- Elementary inequality `y log y - x log x ≤ (y - x) log x + (y - x) + (y - x)^2 / x`
        -- applied to `x = p_v > 0`, `y = pt_v > 0` on `S`:
        have hHbound : shannonEntropy p - shannonEntropy pt ≤
            t * (-(shannonEntropy p + crossLogTerm q p) +
              t * ((1 / Real.log 2) * ∑ v ∈ S, (q.pmf v - p.pmf v) ^ 2 / p.pmf v)) := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hsum_diff : ∑ v ∈ S, (q.pmf v - p.pmf v) = 0 := by
            have hqS : ∑ v ∈ S, q.pmf v = 1 := by
              rw [← q.sum_one]
              refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv => ?_
              have hp0 : p.pmf v = 0 := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
                exact le_antisymm hv (p.nonneg v)
              by_contra hne
              exact absurd (hsupp v (lt_of_le_of_ne (q.nonneg v) (Ne.symm hne))) (by linarith)
            have hpS : ∑ v ∈ S, p.pmf v = 1 := by
              rw [← p.sum_one]
              refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv => ?_
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
              exact le_antisymm hv (p.nonneg v)
            rw [Finset.sum_sub_distrib, hqS, hpS, sub_self]
          have hterm : ∀ v ∈ S,
              pt.pmf v * Real.log (pt.pmf v) - p.pmf v * Real.log (p.pmf v) ≤
              -t * (q.pmf v - p.pmf v) * Real.log (p.pmf v) -
                t * (q.pmf v - p.pmf v) + t ^ 2 * ((q.pmf v - p.pmf v) ^ 2 / p.pmf v) := by
            intro v hv
            have hx : 0 < p.pmf v := (Finset.mem_filter.mp hv).2
            have hy : 0 < pt.pmf v := hpt_pos v hv
            have hlog_ineq : Real.log (pt.pmf v / p.pmf v) ≤ pt.pmf v / p.pmf v - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hy hx)
            have hmul := mul_le_mul_of_nonneg_left hlog_ineq hy.le
            rw [Real.log_div hy.ne' hx.ne'] at hmul
            have halg : pt.pmf v * (pt.pmf v / p.pmf v - 1) =
                (pt.pmf v - p.pmf v) + (pt.pmf v - p.pmf v) ^ 2 / p.pmf v := by
              field_simp [hx.ne']; ring
            have hpt_sub : pt.pmf v - p.pmf v = -t * (q.pmf v - p.pmf v) := by
              dsimp [pt]; ring
            have hsq : (pt.pmf v - p.pmf v) ^ 2 = t ^ 2 * (q.pmf v - p.pmf v) ^ 2 := by
              rw [hpt_sub]; ring
            have hstep : pt.pmf v * Real.log (pt.pmf v) - p.pmf v * Real.log (p.pmf v) =
                (pt.pmf v - p.pmf v) * Real.log (p.pmf v) +
                pt.pmf v * (Real.log (pt.pmf v) - Real.log (p.pmf v)) := by ring
            rw [hstep, hpt_sub]
            have hdiv : (pt.pmf v - p.pmf v) ^ 2 / p.pmf v =
                t ^ 2 * ((q.pmf v - p.pmf v) ^ 2 / p.pmf v) := by
              rw [hsq]; ring
            linarith
          have hHdiff_eq : shannonEntropy p - shannonEntropy pt =
              (1 / Real.log 2) * ∑ v ∈ S, (pt.pmf v * Real.log (pt.pmf v) - p.pmf v * Real.log (p.pmf v)) := by
            unfold shannonEntropy
            rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ S)]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v hv => ?_
              have hx : 0 < p.pmf v := (Finset.mem_filter.mp hv).2
              have hy : 0 < pt.pmf v := hpt_pos v hv
              unfold negPLogP log2
              simp only [not_le.mpr hx, not_le.mpr hy, ite_false]
              field_simp [hlog2.ne']; ring
            · intro v _ hv
              have hp0 : p.pmf v = 0 := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
                exact le_antisymm hv (p.nonneg v)
              have hpt0 : pt.pmf v = 0 := hpt_zero v hv
              simp [negPLogP, hp0, hpt0]
          have hcross_eq : -(shannonEntropy p + crossLogTerm q p) =
              -(1 / Real.log 2) * ∑ v ∈ S, (q.pmf v - p.pmf v) * Real.log (p.pmf v) := by
            have h1 : shannonEntropy p + crossLogTerm q p =
                (1 / Real.log 2) * ∑ v ∈ S, (q.pmf v - p.pmf v) * Real.log (p.pmf v) := by
              unfold shannonEntropy crossLogTerm
              rw [← Finset.sum_add_distrib, ← Finset.sum_subset (Finset.subset_univ S)]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v hv => ?_
                have hx : 0 < p.pmf v := (Finset.mem_filter.mp hv).2
                unfold negPLogP log2
                simp only [not_le.mpr hx, ite_false]
                split_ifs with hqv
                · field_simp [hlog2.ne']; ring
                · have hq0 : q.pmf v = 0 := le_antisymm (not_lt.mp hqv) (q.nonneg v)
                  simp [hq0]; field_simp [hlog2.ne']
              · intro v _ hv
                have hp0 : p.pmf v = 0 := by
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
                  exact le_antisymm hv (p.nonneg v)
                have hq0 : ¬ 0 < q.pmf v := fun h => absurd (hsupp v h) (by linarith)
                simp [negPLogP, hp0, hq0]
            linarith
          rw [hHdiff_eq, hcross_eq]
          have hsum_le := Finset.sum_le_sum hterm
          have hsum_rhs : ∑ v ∈ S, (-t * (q.pmf v - p.pmf v) * Real.log (p.pmf v) -
              t * (q.pmf v - p.pmf v) + t ^ 2 * ((q.pmf v - p.pmf v) ^ 2 / p.pmf v)) =
              -t * (∑ v ∈ S, (q.pmf v - p.pmf v) * Real.log (p.pmf v)) +
                t ^ 2 * (∑ v ∈ S, (q.pmf v - p.pmf v) ^ 2 / p.pmf v) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              show ∀ v, -t * (q.pmf v - p.pmf v) * Real.log (p.pmf v) =
                (-t) * ((q.pmf v - p.pmf v) * Real.log (p.pmf v)) by intro v; ring,
              hsum_diff, mul_zero, sub_zero]
          rw [hsum_rhs] at hsum_le
          have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / Real.log 2)
          linarith
        have hcomb_all : t * (hMS.probCap G q - hMS.probCap G p) ≤
            t * (-(shannonEntropy p + crossLogTerm q p) +
              t * ((1 / Real.log 2) * ∑ v ∈ S, (q.pmf v - p.pmf v) ^ 2 / p.pmf v)) :=
          hCstep.trans (hHstep.trans hHbound)
        exact le_of_mul_le_mul_left hcomb_all ht
      -- Let `t ↓ 0`
      set K := (1 / Real.log 2) * ∑ v ∈ S, (q.pmf v - p.pmf v) ^ 2 / p.pmf v
      have hKnn : 0 ≤ K := by
        dsimp [K]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v hv => ?_)
        have hx : 0 < p.pmf v := (Finset.mem_filter.mp hv).2
        positivity
      have hfinal : hMS.probCap G q - hMS.probCap G p ≤ -(shannonEntropy p + crossLogTerm q p) := by
        by_contra hgt; push Not at hgt
        set gap := hMS.probCap G q - hMS.probCap G p + (shannonEntropy p + crossLogTerm q p)
        have hgap : 0 < gap := by linarith
        let t := min (m / 4) (gap / (2 * (K + 1)))
        have htpos : 0 < t := lt_min (by linarith) (by positivity)
        have htm : t < m / 2 := (min_le_left _ _).trans_lt (by linarith)
        have htK : t * K < gap := by
          have ht1 : t ≤ gap / (2 * (K + 1)) := min_le_right _ _
          have h1 : t * K ≤ gap / (2 * (K + 1)) * K := mul_le_mul_of_nonneg_right ht1 hKnn
          have h2 : gap / (2 * (K + 1)) * K < gap := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
            nlinarith
          linarith
        have hb := ht_bound t htpos htm
        linarith
      linarith [hp_att]
    have hΘpos := weightedCapacity_pos G p
    have h1 : weightedCapacity G p ≤ (2 : ℝ) ^ (-witsenhausenRate G) := by
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
      have h3 : (2 : ℝ) ^ log2 (weightedCapacity G p) = weightedCapacity G p :=
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hΘpos
      rwa [h3] at h2
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    change weightedCapacity G p ≤ (chiInf G)⁻¹ at h1
    rw [one_div]
    exact (le_inv_comm₀ hΘpos (chiInf_pos G)).mp h1
  -- Conclude equality with `sSup`
  refine le_antisymm ?_ ?_
  · refine hge.trans (le_csSup ⟨chiInf G, ?_⟩ ⟨p, rfl⟩)
    rintro _ ⟨q, rfl⟩; exact hle q
  · refine csSup_le ⟨1 / weightedCapacity G p, p, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩; exact hle q

/-- **Proposition 1, finite-block corollary:**
If `ρ > 0` and for every `p : ProbDist V` there exists `j ∈ Finset.Icc 1 m` with
`ρ ^ j ≤ A_j(G, p)`, then `χ_∞(G) ≤ 1 / ρ`. -/
theorem chiInf_le_inv_of_weighted_cover {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hMS : MartonSimonyiInput V) (G : SimpleGraph V) {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : ∀ p : ProbDist V, ∃ j ∈ Finset.Icc 1 m, ρ ^ j ≤ weightedIndepNumber G j p) :
    chiInf G ≤ 1 / ρ := by
  rw [chiInf_eq_weightedCapacity_dual hMS G]
  -- Pick any distribution `p₀` to show the set is nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let p₀ : ProbDist V :=
    { pmf := fun v => if v = v₀ then 1 else 0
      nonneg := fun v => by split_ifs <;> norm_num
      sum_one := by simp }
  refine csSup_le ⟨1 / weightedCapacity G p₀, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨j, hj, hAj⟩ := hcov p
  have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
  have hjR : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hρle : ρ ≤ (weightedIndepNumber G j p) ^ ((1 : ℝ) / (j : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hρ.le j) hAj (by positivity : (0 : ℝ) ≤ 1 / (j : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, mul_one_div_cancel hjR.ne', Real.rpow_one] at h1
    exact h1
  have hΘge : ρ ≤ weightedCapacity G p :=
    hρle.trans (weightedIndepNumber_rpow_le_weightedCapacity G p hjpos)
  exact one_div_le_one_div_of_le hρ hΘge

end InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

