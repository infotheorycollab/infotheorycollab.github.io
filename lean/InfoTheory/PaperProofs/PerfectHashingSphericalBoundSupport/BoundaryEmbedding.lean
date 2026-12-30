import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.InteriorEmbedding
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SimplexMaximum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Lean.Util.CollectAxioms

/-! Restricting to the positive support makes the Euclidean embeddings
precompact as the coordinate distributions approach a boundary point. -/

open Finset Filter Set Topology

open scoped Nat

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

private theorem pairWeight_continuous {k : ℕ} (a b : Fin k) :
    Continuous (fun f => pairWeight k f a b) := by
  by_cases h : a = b
  · simp [pairWeight,h,continuous_const]
  · have he : (fun f : Fin k → ℝ => pairWeight k f a b) =
        fun f => (((k-3)! : ℕ) : ℝ)*elementary ((Finset.univ.erase a).erase b) (k-3) f := by
      funext f
      simp only [pairWeight,if_neg h]
    rw [he]
    change Continuous ((fun _ : Fin k → ℝ => (((k-3)! : ℕ) : ℝ)) *
      elementary ((Finset.univ.erase a).erase b) (k-3))
    exact Continuous.mul continuous_const (elementary_continuous ((Finset.univ.erase a).erase b) (k-3))

set_option maxHeartbeats 500000 in
private theorem positive_simplex_approximation {k : ℕ} (hk : 0 < k)
    (f : Fin k → ℝ) (hf : ∀ a, 0 ≤ f a) (hf1 : ∑ a, f a = 1) :
    ∃ F : ℕ → Fin k → ℝ, (∀ n a, 0 < F n a) ∧ (∀ n, ∑ a, F n a = 1) ∧
      (∀ n a, f a/(1+k) ≤ F n a) ∧ Tendsto F atTop (𝓝 f) := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let F (n : ℕ) (a : Fin k) : ℝ := (f a+ε n)/(1+(k:ℝ)*ε n)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have hden (n : ℕ) : 0 < 1+(k:ℝ)*ε n := by positivity
  have hF (n : ℕ) (a : Fin k) : 0 < F n a :=
    div_pos (add_pos_of_nonneg_of_pos (hf a) (hε n)) (hden n)
  have hF1 (n : ℕ) : ∑ a, F n a = 1 := by
    simp only [F,← Finset.sum_div,Finset.sum_add_distrib,hf1,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact div_self (hden n).ne'
  have hlower (n : ℕ) (a : Fin k) : f a/(1+k) ≤ F n a := by
    have hdle : 1+(k:ℝ)*ε n ≤ 1+k := by
      have h : (k:ℝ)*ε n ≤ k := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hε1 n) hk0.le
      linarith only [h]
    calc
      f a/(1+k) ≤ f a/(1+(k:ℝ)*ε n) := div_le_div_of_nonneg_left (hf a) (hden n) hdle
      _ ≤ F n a := div_le_div_of_nonneg_right (le_add_of_nonneg_right (hε n).le) (hden n).le
  have εlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hFlim : Tendsto F atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro a
    have hn : Tendsto (fun n => f a+ε n) atTop (𝓝 (f a)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := f a)).add εlim
    have hd : Tendsto (fun n => 1+(k:ℝ)*ε n) atTop (𝓝 (1:ℝ)) := by
      simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (k:ℝ))).mul εlim)
    have hq := hn.div hd one_ne_zero
    change Tendsto (fun n => (f a+ε n)/(1+(k:ℝ)*ε n)) atTop (𝓝 (f a/1)) at hq
    rw [div_one] at hq
    exact hq
  exact ⟨F,hF,hF1,hlower,hFlim⟩

private theorem bounded_energy_subsequence {k d : ℕ} (f : Fin k → ℝ)
    (S : Finset (Fin k)) (hf : ∀ a ∈ S, 0 < f a) (F : ℕ → Fin k → ℝ)
    (hF : ∀ n a, 0 ≤ F n a) (hlower : ∀ n a, f a/(1+k) ≤ F n a)
    (z : ℕ → Fin k → EuclideanSpace ℝ (Fin d)) (R : ℝ) (hR : 0 ≤ R)
    (hzbound : ∀ n, (∑ a, F n a*‖z n a‖^2) ≤ R) :
    ∃ (W : S → EuclideanSpace ℝ (Fin d)) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => fun a : S => z (σ n) a.val) atTop (𝓝 W) := by
  let V := EuclideanSpace ℝ (Fin d)
  let B (a : S) := Real.sqrt (R*(1+k)/f a.val)
  let K : Set (S → V) := Set.univ.pi fun a => Metric.closedBall 0 (B a)
  have hK : IsCompact K := isCompact_univ_pi fun a => isCompact_closedBall _ _
  let Z (n : ℕ) (a : S) : V := z n a.val
  have ha (a : S) : 0 < f a.val := hf a.val a.property
  have hZ (n : ℕ) : Z n ∈ K := by
    intro a _
    change Z n a ∈ Metric.closedBall 0 (B a)
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖z n a.val‖ ≤ Real.sqrt (R*(1+k)/f a.val)
    have hk1 : (0:ℝ) < 1+k := by positivity
    have hB : 0 ≤ R*(1+k)/f a.val := div_nonneg (mul_nonneg hR hk1.le) (ha a).le
    have hz : F n a.val*‖z n a.val‖^2 ≤ R := by
      have h := Finset.single_le_sum
        (f := fun i : Fin k => F n i*‖z n i‖^2) (fun i _ => mul_nonneg (hF n i) (sq_nonneg _))
        (Finset.mem_univ a.val)
      exact h.trans (hzbound n)
    have hh := (mul_le_mul_of_nonneg_right (hlower n a.val) (sq_nonneg ‖z n a.val‖)).trans hz
    have hsquare : ‖z n a.val‖^2 ≤ R*(1+k)/f a.val := (le_div_iff₀ (ha a)).2 (by
      calc
        _ = (f a.val/(1+k)*‖z n a.val‖^2)*(1+k) := by field_simp [hk1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hh hk1.le)
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hB]
  obtain ⟨W,_,σ,hσ,hW⟩ := hK.tendsto_subseq hZ
  exact ⟨W,σ,hσ,hW⟩

set_option maxHeartbeats 600000 in
/-- The Euclidean embedding for arbitrary distributions, with the exact
distribution-dependent upper bound on its weighted energy. -/
theorem supported_hash_embedding {d : ℕ} (hk : 4 ≤ d+1) (f : Fin (d+1) → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hf1 : ∑ a, f a = 1) :
    let S := (Finset.univ : Finset (Fin (d+1))).filter (fun a => 0 < f a)
    ∃ z : S → EuclideanSpace ℝ (Fin d),
      (∀ a b : S, pairWeight (d+1) f a.val b.val ≤ ‖z a-z b‖^2) ∧
      (∑ a : S, f a.val*‖z a‖^2) ≤
        ((((d+1-2)! : ℕ) : ℝ)/((d+1 : ℕ) : ℝ)) * elementary Finset.univ (d+1-2) f := by
  classical
  intro S
  let k := d+1
  let c : ℝ := (((k-2)! : ℕ) : ℝ)/(k:ℝ)
  let R := c * ((Nat.choose k (k-2) : ℝ)/(k:ℝ)^(k-2))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨F,hF,hF1,hlower,hFlim⟩ :=
    positive_simplex_approximation (show 0 < k by dsimp [k]; omega) f hf hf1
  have hE (n : ℕ) : c*elementary Finset.univ (k-2) (F n) ≤ R := by
    have hr : k-2 = (k-4)+2 := by dsimp [k]; omega
    have h := elementary_simplex_maximum (k-4) (fun a => (hF n a).le) (hF1 n)
    rw [← hr,Fintype.card_fin] at h
    exact mul_le_mul_of_nonneg_left h hc
  choose z hzdist hzbound using fun n : ℕ => interior_hash_embedding hk (F n) (hF n) (hF1 n)
  obtain ⟨W,σ,hσ,hW⟩ := bounded_energy_subsequence f S
    (fun a ha => (Finset.mem_filter.mp ha).2) F (fun n a => (hF n a).le) hlower
    z R hR (fun n => (hzbound n).trans (hE n))
  have hFσ : Tendsto (F ∘ σ) atTop (𝓝 f) := hFlim.comp hσ.tendsto_atTop
  have hWσ (a : S) : Tendsto (fun j => z (σ j) a.val) atTop (𝓝 (W a)) :=
    (tendsto_pi_nhds.mp hW) a
  refine ⟨W,?_,?_⟩
  · intro a b
    apply le_of_tendsto_of_tendsto' ((pairWeight_continuous a.val b.val).continuousAt.tendsto.comp hFσ)
      (((hWσ a).sub (hWσ b)).norm.pow 2)
    exact fun n => hzdist (σ n) a.val b.val
  · have hEσ : Tendsto (fun n => c*elementary Finset.univ (k-2) (F (σ n))) atTop
        (𝓝 (c*elementary Finset.univ (k-2) f)) :=
      tendsto_const_nhds.mul ((elementary_continuous _ _).continuousAt.tendsto.comp hFσ)
    have hsumσ : Tendsto (fun n => ∑ a : S, F (σ n) a.val*‖z (σ n) a.val‖^2) atTop
        (𝓝 (∑ a : S, f a.val*‖W a‖^2)) :=
      tendsto_finsetSum _ fun a _ => ((tendsto_pi_nhds.mp hFσ) a.val).mul ((hWσ a).norm.pow 2)
    apply le_of_tendsto_of_tendsto' hsumσ hEσ
    intro n
    rw [Finset.sum_coe_sort S (fun a : Fin k => F (σ n) a * ‖z (σ n) a‖^2)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_nonneg (hF (σ n) i).le (sq_nonneg _))).trans (hzbound (σ n))

run_cmd do
  for result in #[``supported_hash_embedding] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
