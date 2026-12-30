import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedConverse
import InfoTheory.Bridge.ChannelCoding

/-!
# A boundary genie for repeated deletion traces

Use the single-strand split for each independent copy of the same word.
The entropy argument adapts the private tagged product calculation in
DnaStorageUnorderedChannelSupport.BlockCapacity to this output alphabet.
-/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- Independent deletion traces of a common input, with deletion probability q. -/
noncomputable def traceDMC (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T n : ℕ) :
    DMC (Fin n → Bool) (Fin T → Trace n) where
  trans x y := ∏ i, (deletionDMC q hq hq' n).trans x (y i)
  nonneg x y := Finset.prod_nonneg fun _ _ => (deletionDMC q hq hq' n).nonneg _ _
  sum_one x := by
    rw [← Fintype.prod_sum (fun (_ : Fin T) y => (deletionDMC q hq hq' n).trans x y)]
    simp [DMC.sum_one]

/-- The limsup of normalized block mutual information in bits. -/
noncomputable def traceCapacity (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T : ℕ) :=
  Filter.limsup (fun n : ℕ => (traceDMC q hq hq' T n).capacity / n) Filter.atTop

private theorem pmf_ext {Y : Type*} [Fintype Y] {P Q : ProbDist Y}
    (h : ∀ y, P.pmf y = Q.pmf y) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

private def taggedProduct {X A B Y Z : Type*}
    [Fintype X] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z]
    (U : DMC A Y) (V : DMC B Z) (a : X → A) (b : X → B) : DMC X (Y × Z) where
  trans x yz := U.trans (a x) yz.1 * V.trans (b x) yz.2
  nonneg x yz := mul_nonneg (U.nonneg _ _) (V.nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, V.sum_one, mul_one, U.sum_one]

private lemma taggedProduct_mi_le {X A B Y Z : Type*}
    [Fintype X] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z]
    (U : DMC A Y) (V : DMC B Z) (a : X → A) (b : X → B) (P : ProbDist X) :
    (taggedProduct U V a b).mutualInfo P ≤ U.mutualInfo (P.map a) + V.mutualInfo (P.map b) := by
  classical
  let J := ((taggedProduct U V a b).joint P).snd
  have hfst : J.fst = (U.joint (P.map a)).snd := by
    apply pmf_ext
    intro y
    change (∑ z : Z, ∑ x : X, P.pmf x * (U.trans (a x) y * V.trans (b x) z)) =
      ∑ u : A, (P.map a).pmf u * U.trans u y
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.mul_sum, V.sum_one, mul_one]
    exact sum_pmf_mul_comp P a (fun u => U.trans u y)
  have hsnd : J.snd = (V.joint (P.map b)).snd := by
    apply pmf_ext
    intro z
    change (∑ y : Y, ∑ x : X, P.pmf x * (U.trans (a x) y * V.trans (b x) z)) =
      ∑ v : B, (P.map b).pmf v * V.trans v z
    rw [Finset.sum_comm]
    simp_rw [mul_comm (U.trans _ _), ← mul_assoc, ← Finset.mul_sum, U.sum_one, mul_one]
    exact sum_pmf_mul_comp P b (fun v => V.trans v z)
  have hrow (x : X) :
      dmcRow (taggedProduct U V a b) x = (dmcRow U (a x)).prod (dmcRow V (b x)) := rfl
  have hcond :
      (∑ x : X, P.pmf x * shannonEntropy (dmcRow (taggedProduct U V a b) x)) =
      (∑ u : A, (P.map a).pmf u * shannonEntropy (dmcRow U u)) +
      (∑ v : B, (P.map b).pmf v * shannonEntropy (dmcRow V v)) := by
    simp_rw [hrow, shannonEntropy_prod, mul_add, Finset.sum_add_distrib]
    rw [sum_pmf_mul_comp P a (fun u => shannonEntropy (dmcRow U u)),
      sum_pmf_mul_comp P b (fun v => shannonEntropy (dmcRow V v))]
  have hout := shannonEntropy_subadd J
  rw [hfst, hsnd] at hout
  simp only [Known.mutualInfo_eq_entropy_output_sub]
  change shannonEntropy J - _ ≤ _
  unfold shannonEntropy dmcRow at hcond
  linarith


variable (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (T : ℕ)
include hd₀ hd₁

private noncomputable def splitChannel (n m : ℕ) :
    DMC (Fin (n+m) → Bool) ((Fin T → Trace n) × (Fin T → Trace m)) :=
  taggedProduct (traceDMC d hd₀ hd₁ T n) (traceDMC d hd₀ hd₁ T m)
    (fun x i => x (Fin.castAdd m i)) (fun x i => x (Fin.natAdd n i))

private def concat {n m : ℕ} (z : (Fin T → Trace n) × (Fin T → Trace m)) :
    Fin T → Trace (n + m) := fun i => appendTrace (z.1 i, z.2 i)

private theorem split_row (n m : ℕ) (x : Fin (n+m) → Bool) (y : Fin T → Trace (n+m)) :
    (∑ z, if concat T z = y then (splitChannel d hd₀ hd₁ T n m).trans x z else 0) =
    (traceDMC d hd₀ hd₁ T (n+m)).trans x y := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Fin T) (fun _ => Trace n) (fun _ => Trace m)
  rw [← Equiv.sum_comp e]
  refine Eq.trans ?_ (taggedRow_pushforward d (n := n) (m := m) (fun _ => x) y)
  apply Finset.sum_congr rfl
  intro z _
  unfold taggedRow
  rw [Finset.prod_mul_distrib]
  rfl

private theorem split_joint (n m : ℕ) (P : ProbDist (Fin (n+m) → Bool)) :
    ((splitChannel d hd₀ hd₁ T n m).joint P).map (Prod.map id (concat T)) =
      (traceDMC d hd₀ hd₁ T (n + m)).joint P := by
  classical
  apply pmf_ext
  rintro ⟨x,y⟩
  simp only [ProbDist.map, DMC.joint, Prod.map, id_eq, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  have h (x' : Fin (n+m) → Bool) :
      (∑ z, if x' = x ∧ concat T z = y then
        P.pmf x' * (splitChannel d hd₀ hd₁ T n m).trans x' z else 0) =
      if x' = x then P.pmf x * (traceDMC d hd₀ hd₁ T (n+m)).trans x y else 0 := by
    by_cases hx : x' = x
    · subst x'
      simp only [true_and, ite_true]
      rw [← split_row d hd₀ hd₁ T n m x y, Finset.mul_sum]
      simp only [mul_ite, mul_zero]
    · simp [hx]
  simp_rw [h]
  simp

theorem traceDMC_subadditive (n m : ℕ) :
    (traceDMC d hd₀ hd₁ T (n+m)).capacity ≤
      (traceDMC d hd₀ hd₁ T n).capacity + (traceDMC d hd₀ hd₁ T m).capacity := by
  apply csSup_le (Known.capacity_set_nonempty _)
  rintro _ ⟨P, rfl⟩
  calc
    _ ≤ (splitChannel d hd₀ hd₁ T n m).mutualInfo P := by
      unfold DMC.mutualInfo
      rw [← split_joint d hd₀ hd₁ T n m P]
      exact mutualInfo_map_right_le _ _
    _ ≤ _ := (taggedProduct_mi_le _ _ _ _ P).trans
      (add_le_add (Known.mutualInfo_le_capacity _ _) (Known.mutualInfo_le_capacity _ _))

theorem traceDMC_le_length (n : ℕ) : (traceDMC d hd₀ hd₁ T n).capacity ≤ n := by
  refine (Known.capacity_le_log_card_input _).trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, log2, Real.log_pow]
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp

theorem traceDMC_blocks (m k r : ℕ) :
    (traceDMC d hd₀ hd₁ T (k*m+r)).capacity ≤
      (k : ℝ) * (traceDMC d hd₀ hd₁ T m).capacity + r := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_add]; simpa using traceDMC_le_length d hd₀ hd₁ T r
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, Nat.cast_succ]
    linarith [traceDMC_subadditive d hd₀ hd₁ T (k*m+r) m]

theorem traceDMC_block_bound (n : ℕ) {m : ℕ} (hm : 0 < m) :
    (traceDMC d hd₀ hd₁ T n).capacity + 1 ≤
      (n:ℝ) * ((traceDMC d hd₀ hd₁ T m).capacity / m) + m := by
  have hb := traceDMC_blocks d hd₀ hd₁ T m (n / m) (n % m)
  rw [Nat.div_add_mod' n m] at hb
  have hq : ((n / m : ℕ) : ℝ) ≤ (n:ℝ) / m := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr
    exact_mod_cast Nat.div_mul_le_self n m
  have hr : ((n % m : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast Nat.mod_lt n hm
  have hc := mul_le_mul_of_nonneg_right hq (Known.capacity_nonneg (traceDMC d hd₀ hd₁ T m))
  rw [div_mul_eq_mul_div, mul_div_assoc] at hc
  linarith

open Filter Topology

/-- The block-genie upper bound for the actual limsup capacity. -/
theorem traceCapacity_le_block {m : ℕ} (hm : 0 < m) :
    traceCapacity d hd₀ hd₁ T ≤ (traceDMC d hd₀ hd₁ T m).capacity / m := by
  let C := (traceDMC d hd₀ hd₁ T m).capacity / m
  have hl : Tendsto (fun n : ℕ => C + (m:ℝ) / n) atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds (x := C)).add
      (tendsto_const_nhds (x := (m:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  refine le_trans ?_ hl.limsup_eq.le
  apply limsup_le_limsup
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn), add_mul, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
    unfold C
    linarith [traceDMC_block_bound d hd₀ hd₁ T n hm]
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun n =>
      div_nonneg (Known.capacity_nonneg _) (Nat.cast_nonneg n)
  · exact hl.isBoundedUnder_le

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``traceDMC_subadditive, ``traceDMC_block_bound, ``traceCapacity_le_block] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
