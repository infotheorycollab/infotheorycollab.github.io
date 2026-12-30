import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SymmetricPair
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Stationary BSC information rate and pair converse. The output entropy
increments decrease to a limit, which is also their Cesàro limit. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational Finset Filter
open scoped Topology
noncomputable section

variable (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (S : StationaryInput)

def out (n : ℕ) := noisy (S.law n) p hp hu

/-- Drop a boundary symbol through the actual memoryless channel. -/
lemma out_edge (n : ℕ) (g : Words (n+1) → Words n)
    (e : Bool × Words n ≃ Words (n+1)) (i : Fin (n+1))
    (hg : (S.law (n+1)).map g = S.law n)
    (he : ∀ b y, g (e (b,y)) = y)
    (hf : ∀ x b y, ((bsc p hp hu).power (n+1)).trans x (e (b,y)) =
      (bsc p hp hu).trans (x i) b * ((bsc p hp hu).power n).trans (g x) y) :
    (out p hp hu S (n+1)).map g = out p hp hu S n := by
  classical
  let W := bsc p hp hu
  let P := S.law (n+1)
  have test (f : Words n → ℝ) :
      av ((out p hp hu S (n+1)).map g) f = av (out p hp hu S n) f := by
    unfold av
    rw [← sum_pmf_mul_comp]
    change (∑ z, (∑ x, P.pmf x * (W.power (n+1)).trans x z) * f (g z)) =
      ∑ y, (∑ u, (S.law n).pmf u * (W.power n).trans u y) * f y
    rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← hg, ← sum_pmf_mul_comp P g (fun u => (W.power n).trans u y)]
    simp only [W, he, hf, ← sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, ← sum_mul, (bsc p hp hu).sum_one, one_mul]
  apply probDist_eq_of_pmf
  intro y
  simpa [av] using test (fun z => if z = y then 1 else 0)

def front (n : ℕ) (y : Words (n+1)) : Words n := fun j => y j.castSucc
def back (n : ℕ) (y : Words (n+1)) : Words n := fun j => y j.succ
def splitEnd (n : ℕ) (y : Words (n+1)) := (y (Fin.last n), front n y)

lemma out_front (n : ℕ) : (out p hp hu S (n+1)).map (front n) = out p hp hu S n := by
  apply out_edge p hp hu S n _ (Fin.snocEquiv fun _ => Bool) (Fin.last n)
  · have h := S.window (n+1) 0 n (by omega)
    have e : (fun x : Words (n+1) => fun j : Fin n => bitAt (0+j.val) x) = front n := by
      funext x j
      simp [front, bitAt, show j.val < n+1 by omega]; rfl
    exact e ▸ h
  · intro b y; funext j; simp [front]
  · intro x b y
    simp only [DMC.power, Fin.prod_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_last,
      Fin.snoc_castSucc, front]
    rw [mul_comm]

lemma out_back (n : ℕ) : (out p hp hu S (n+1)).map (back n) = out p hp hu S n := by
  apply out_edge p hp hu S n _ (Fin.consEquiv fun _ => Bool) 0
  · have h := S.window (n+1) 1 n (by omega)
    have e : (fun x : Words (n+1) => fun j : Fin n => bitAt (1+j.val) x) = back n := by
      funext x j
      simp [back, bitAt, Nat.add_comm 1, show j.val+1 < n+1 by omega]; rfl
    exact e ▸ h
  · intro b y; funext j; simp [back]
  · intro x b y
    simp only [DMC.power, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ, back]

def increment (n : ℕ) := condEntropy ((out p hp hu S (n+1)).map (splitEnd n))

theorem increment_eq (n : ℕ) :
    increment p hp hu S n =
      shannonEntropy (out p hp hu S (n+1)) - shannonEntropy (out p hp hu S n) := by
  have hi : Function.Injective (splitEnd n) := by
    intro x y h
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) j
  unfold increment condEntropy
  rw [shannonEntropy_map_of_injective _ hi, ← map_snd_eq_snd, map_comp_eq]
  change _ - shannonEntropy ((out p hp hu S (n+1)).map (front n)) = _
  rw [out_front]

theorem increment_anti : Antitone (increment p hp hu S) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := condEntropy_le_map_right ((out p hp hu S (n+2)).map (splitEnd (n+1))) (back n)
  rw [map_comp_eq] at h
  have e : Prod.map (id : Bool → Bool) (back n) ∘ splitEnd (n+1) =
      splitEnd n ∘ back (n+1) := by rfl
  rw [e, ← map_comp_eq, out_back] at h
  exact h

theorem gap_eq (n : ℕ) :
    outputGap (bscWindow (S.law (n+1)) p hp hu) =
      Real.log 2 - Real.log 2 * increment p hp hu S n := by
  let f := fun y : Words (n+1) => (front n y, y (Fin.last n))
  have hi : Function.Injective f := by
    intro x y h
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg Prod.snd h
    · exact congrFun (congrArg Prod.fst h) j
  change outputGap ((out p hp hu S (n+1)).map f) = _
  unfold outputGap
  rw [shannonEntropy_map_of_injective _ hi, ← map_fst_eq_fst, map_comp_eq, increment_eq]
  have e : Prod.fst ∘ f = front n := rfl
  rw [e, out_front]

lemma block_bsc_mi (n : ℕ) :
    ((bsc p hp hu).power n).mutualInfo (S.law n) =
      shannonEntropy (out p hp hu S n) - n * binaryEntropy p := by
  let W := bsc p hp hu
  have hrow (b : Bool) : shannonEntropy (dmcRow W b) = binaryEntropy p := by
    cases b <;> simp [shannonEntropy, dmcRow, W, bsc, binaryEntropy, add_comm]
  have hpow (x : Words n) : shannonEntropy (dmcRow (W.power n) x) = n * binaryEntropy p := by
    change shannonEntropy (piProdDist (fun i => dmcRow W (x i))) = _
    rw [shannonEntropy_piProdDist]
    simp [hrow]
  change mutualInfo ((W.power n).joint (S.law n)) = _
  unfold mutualInfo
  rw [dmc_joint_fst, dmc_joint_shannonEntropy]
  simp only [hpow, ← sum_mul, (S.law n).sum_one, one_mul]
  unfold out noisy
  unfold W
  ring

/-- Stationary BSC rate in nats and the gap inequality for every window. -/
theorem bsc_rate_gap :
    ∃ R, Tendsto (fun n : ℕ => Real.log 2 * ((bsc p hp hu).power n).mutualInfo (S.law n) / n)
      atTop (𝓝 R) ∧ ∀ k, outputGap (bscWindow (S.law (k+1)) p hp hu) ≤
        Real.log 2 - Real.binEntropy p - R := by
  let a := increment p hp hu S
  have hb : BddBelow (Set.range a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact condEntropy_nonneg _
  have ha : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf (increment_anti p hp hu S) hb
  have ht (n : ℕ) : ∑ i ∈ range n, a i = shannonEntropy (out p hp hu S n) := by
    unfold a
    simp only [increment_eq]
    rw [sum_range_sub (fun i => shannonEntropy (out p hp hu S i)),
      shannonEntropy_eq_zero_of_card_le_one (out p hp hu S 0) (by simp), sub_zero]
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨Real.log 2 * (⨅ n, a n) - Real.binEntropy p, ?_, ?_⟩
  · refine Tendsto.congr' ?_ ((tendsto_const_nhds (x := Real.log 2) |>.mul ha.cesaro).sub
      (tendsto_const_nhds (x := Real.binEntropy p)))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp only [ht, block_bsc_mi, binaryEntropy_eq_binEntropy hp hu]
    field_simp [hl.ne']
  · intro k
    rw [gap_eq]
    have h : (⨅ n, a n) ≤ increment p hp hu S k := ciInf_le hb k
    linarith only [mul_le_mul_of_nonneg_left h hl.le]

/-- BSC branch of Lemma 4. The same rate works for every admissible k. -/
theorem bsc_pair_converse :
    let t := (1-2*p)^2
    ∃ R, Tendsto (fun n : ℕ => Real.log 2 * ((bsc p hp hu).power n).mutualInfo (S.law n) / n)
      atTop (𝓝 R) ∧ t*S.bias^2/2 ≤ Real.log 2-Real.binEntropy p-R ∧
      ∀ k : ℕ, 1 ≤ k → k*t ≤ 1/2 →
      (1-2*(k:ℝ)*t)*(t*S.bias^2/2) + t^2*(∑ j ∈ range k, S.r (j+1)^2/2) -
        (k:ℝ)^2*t^3 ≤ Real.log 2-Real.binEntropy p-R := by
  intro t
  obtain ⟨R,hr,hg⟩ := bsc_rate_gap p hp hu S
  refine ⟨R,hr,(bsc_window_pair p hp hu S 0).1.trans (hg 0), ?_⟩
  intro k _ _
  refine le_trans ?_ ((bsc_window_pair p hp hu S k).2.trans (hg k))
  have h : (∑ i : Fin k, S.r (k-i.val)^2) = ∑ j ∈ range k, S.r (j+1)^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => S.r (k-i)^2) k,
      ← sum_range_reflect (fun j => S.r (j+1)^2) k]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show k-1-j+1 = k-j by omega]
  rw [h, ← sum_div]
  have ht : 0 ≤ t := sq_nonneg _
  change _ ≤ (1-2*(k:ℝ)*t)*(t*S.bias^2/2) + t^2*(∑ j ∈ range k, S.r (j+1)^2)/2 -
    (k:ℝ)^2*t^3/2
  linarith only [show 0 ≤ (k:ℝ)^2*t^3 by positivity]

end

run_cmd do
  for result in #[``out_edge, ``out_front, ``out_back, ``increment_eq, ``increment_anti,
      ``gap_eq, ``block_bsc_mi, ``bsc_rate_gap, ``bsc_pair_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
