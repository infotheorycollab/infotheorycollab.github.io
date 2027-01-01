import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.SpectralTails
import InfoTheory.Known.Certificates.QuantumEntropyConeFourParty
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sharp Rényi-α Tail Lower Bound for Theorem 3(3) (`thm:spectral-tails`)

Closes Handover 1(f):
Proves the sharp Round 8 Jensen/tail-distribution Rényi-$\alpha$ lower bound~\eqref{eq:renyi-tail}
for every $\alpha \in (0, 1)$, every finite spectrum $\lambda : \mathrm{Fin}\,r \to \mathbb{R}$
($r \ge 2$) with $\lambda_0 = 1 - u$ and $0 < u < 1$ (no domain cap on $u$):
$$S_\alpha(\lambda) \coloneqq \frac{1}{1-\alpha}\log_2\!\Big(\sum_{i=0}^{r-1} \lambda_i^\alpha\Big)
  > \frac{s - h_2(u)}{u} - \frac{\alpha}{1-\alpha}\log_2\frac{1}{u},$$
and deduces divergence $S_\alpha(\rho_{n,T}) \to +\infty$ directly from~\eqref{eq:renyi-tail}.
-/

open scoped BigOperators ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory

/-- **Theorem 3(3) sharp bound~\eqref{eq:renyi-tail} (`MATCH`):**
    For any $\alpha \in (0, 1)$, any $r \ge 2$, any probability distribution $\lambda : \mathrm{Fin}\,r \to \mathbb{R}$
    with $\lambda_0 = 1 - u$ ($0 < u < 1$), and $s = \sum_{i} \mathrm{negPLogP}(\lambda_i)$:
    $$\frac{1}{1-\alpha}\log_2\!\Big(\sum_{i : \mathrm{Fin}\,r} \lambda_i^\alpha\Big)
      > \frac{s - h_2(u)}{u} - \frac{\alpha}{1-\alpha}\log_2\frac{1}{u}.$$ -/
theorem spectral_tails_renyi_sharp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {r : ℕ} (hr : 2 ≤ r)
    (lam : Fin r → ℝ) (h0 : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hmax : lam ⟨0, by omega⟩ = 1 - u) :
    let s := ∑ i : Fin r, negPLogP (lam i)
    (s - binaryEntropy u) / u - (α / (1 - α)) * log2 (1 / u) <
      (1 / (1 - α)) * log2 (∑ i : Fin r, lam i ^ α) := by
  dsimp only
  have h1α : 0 < 1 - α := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m : ℕ := r - 1
  have hr_eq : r = m + 1 := by omega
  let q : Fin m → ℝ := fun j => lam ⟨j.val + 1, by omega⟩ / u
  have hq0 : ∀ j, 0 ≤ q j := fun j => div_nonneg (h0 _) hu0.le
  have hsplit_sum : ∀ f : Fin r → ℝ,
      ∑ i : Fin r, f i = f ⟨0, by omega⟩ + ∑ j : Fin m, f ⟨j.val + 1, by omega⟩ := by
    intro f
    have h1 := Fin.sum_univ_succ (n := m) (fun k : Fin (m + 1) => f ⟨k.val, by omega⟩)
    have h2 : ∑ i : Fin r, f i = ∑ k : Fin (m + 1), f ⟨k.val, by omega⟩ := by
      let e : Fin (m + 1) ≃ Fin r := finCongr hr_eq.symm
      rw [← e.sum_comp]; rfl
    rw [h2, h1]; rfl
  have htail_sum : ∑ j : Fin m, lam ⟨j.val + 1, by omega⟩ = u := by
    have hs := hsplit_sum lam
    rw [hsum, hmax] at hs
    linarith
  have hqsum : ∑ j : Fin m, q j = 1 := by
    simp only [q, ← Finset.sum_div, htail_sum, div_self hu0.ne']
  -- Entropy identity: s = binaryEntropy u + u * H(q)
  have htail_ent : ∀ j : Fin m,
      negPLogP (lam ⟨j.val + 1, by omega⟩) =
        lam ⟨j.val + 1, by omega⟩ * (-log2 u) + u * negPLogP (q j) := by
    intro j
    rcases eq_or_lt_of_le (h0 ⟨j.val + 1, by omega⟩) with hzero | hpos
    · have hqz : q j = 0 := by simp [q, ← hzero]
      rw [← hzero, hqz]; simp [negPLogP]
    · have hqpos : 0 < q j := div_pos hpos hu0
      unfold negPLogP log2
      rw [if_neg (not_le.mpr hpos), if_neg (not_le.mpr hqpos)]
      simp only [q]
      rw [Real.log_div hpos.ne' hu0.ne']
      field_simp [hu0.ne', hlog2.ne']
      ring
  have hs_eq : (∑ i : Fin r, negPLogP (lam i)) =
      binaryEntropy u + u * ∑ j : Fin m, negPLogP (q j) := by
    rw [hsplit_sum (fun i => negPLogP (lam i)), hmax]
    simp_rw [htail_ent]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, htail_sum, ← Finset.mul_sum]
    unfold binaryEntropy negPLogP
    rw [if_neg (not_le.mpr hu0)]
    ring
  set Hq : ℝ := ∑ j : Fin m, negPLogP (q j)
  have hHq_eq : ((∑ i : Fin r, negPLogP (lam i)) - binaryEntropy u) / u = Hq := by
    rw [hs_eq]; field_simp [hu0.ne']; ring
  -- Jensen on S_+ = {j | 0 < q j} for convex function exp:
  -- exp((1 - α) * (Real.log 2) * Hq) ≤ ∑ j ∈ S_+, q j * exp((1 - α) * (-Real.log (q j)))
  --                                   = ∑ j ∈ S_+, q j ^ α ≤ ∑ j, q j ^ α
  let Spos : Finset (Fin m) := Finset.univ.filter fun j => 0 < q j
  have hSpos_sum : ∑ j ∈ Spos, q j = 1 := by
    rw [← hqsum]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact le_antisymm hj (hq0 j)
  have hSpos_ent : ∑ j ∈ Spos, q j * ((1 - α) * (-Real.log (q j))) =
      (1 - α) * Real.log 2 * Hq := by
    have h1 : Hq = ∑ j ∈ Spos, negPLogP (q j) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      have hqz : q j = 0 := le_antisymm hj (hq0 j)
      simp [negPLogP, hqz]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hqpos : 0 < q j := (Finset.mem_filter.mp hj).2
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hqpos)]
    field_simp [hlog2.ne']
  have hjensen : Real.exp ((1 - α) * Real.log 2 * Hq) ≤ ∑ j : Fin m, q j ^ α := by
    rw [← hSpos_ent]
    have hconv := convexOn_exp.map_sum_le
      (t := Spos) (w := q) (p := fun j => (1 - α) * (-Real.log (q j)))
      (fun j _ => hq0 j) hSpos_sum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    refine le_trans hconv ?_
    have hterm : ∀ j ∈ Spos, q j * Real.exp ((1 - α) * (-Real.log (q j))) = q j ^ α := by
      intro j hj
      have hqpos : 0 < q j := (Finset.mem_filter.mp hj).2
      rw [Real.rpow_def_of_pos hqpos]
      conv_lhs => rw [← Real.exp_log hqpos]
      rw [← Real.exp_add]
      congr 1
      rw [Real.log_exp]; ring
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_le_univ_sum_of_nonneg fun j => Real.rpow_nonneg (hq0 j) α
  -- Now Tr(ρ^α) = (1 - u)^α + u^α * ∑ j, q_j^α > u^α * exp((1 - α) * log 2 * Hq)
  have hZ_split : ∑ i : Fin r, lam i ^ α =
      (1 - u) ^ α + u ^ α * ∑ j : Fin m, q j ^ α := by
    rw [hsplit_sum (fun i => lam i ^ α), hmax, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [q]
    rw [Real.div_rpow (h0 _) hu0.le]
    have huα : u ^ α ≠ 0 := (Real.rpow_pos_of_pos hu0 α).ne'
    field_simp [huα]
  have h1u_pos : 0 < (1 - u) ^ α := Real.rpow_pos_of_pos (by linarith) α
  have huα_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu0 α
  have hZ_gt : u ^ α * Real.exp ((1 - α) * Real.log 2 * Hq) < ∑ i : Fin r, lam i ^ α := by
    rw [hZ_split]
    have hmul := mul_le_mul_of_nonneg_left hjensen huα_pos.le
    linarith
  have hlog_lt : Real.log (u ^ α * Real.exp ((1 - α) * Real.log 2 * Hq)) <
      Real.log (∑ i : Fin r, lam i ^ α) :=
    Real.log_lt_log (mul_pos huα_pos (Real.exp_pos _)) hZ_gt
  rw [Real.log_mul huα_pos.ne' (Real.exp_pos _).ne', Real.log_rpow hu0, Real.log_exp] at hlog_lt
  rw [hHq_eq]
  unfold log2
  rw [one_div, Real.log_inv]
  have hdiv := div_lt_div_of_pos_right hlog_lt (mul_pos h1α hlog2)
  have hlhs : (α * Real.log u + (1 - α) * Real.log 2 * Hq) / ((1 - α) * Real.log 2) =
      Hq - α / (1 - α) * (-Real.log u / Real.log 2) := by
    field_simp [h1α.ne', hlog2.ne']; ring
  have hrhs : Real.log (∑ i : Fin r, lam i ^ α) / ((1 - α) * Real.log 2) =
      (1 / (1 - α)) * (Real.log (∑ i : Fin r, lam i ^ α) / Real.log 2) := by
    field_simp [h1α.ne', hlog2.ne']
  linarith

/-- Order the spectrum of a density matrix with the largest eigenvalue at index zero. -/
noncomputable def sortedSpectrum {d : ℕ} (ρ : DensityMatrix d) : Fin d → ℝ :=
  fun i => ρ.posSemidef.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i)

private lemma sum_sortedSpectrum {d : ℕ} (ρ : DensityMatrix d) (f : ℝ → ℝ) :
    (∑ i : Fin d, f (sortedSpectrum ρ i)) =
      ∑ i : Fin d, f (ρ.posSemidef.isHermitian.eigenvalues i) := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let cast : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
  calc
    _ = ∑ j, f (ρ.posSemidef.isHermitian.eigenvalues₀ j) := cast.sum_comp _
    _ = _ := (e.symm.sum_comp (fun j => f (ρ.posSemidef.isHermitian.eigenvalues₀ j))).symm

private lemma sortedSpectrum_nonneg {d : ℕ} (ρ : DensityMatrix d) (i : Fin d) :
    0 ≤ sortedSpectrum ρ i := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let j : Fin (Fintype.card (Fin d)) := Fin.cast (Fintype.card_fin d).symm i
  have h := ρ.posSemidef.eigenvalues_nonneg (e j)
  change 0 ≤ ρ.posSemidef.isHermitian.eigenvalues₀ (e.symm (e j)) at h
  simpa [sortedSpectrum, j] using h

private lemma sortedSpectrum_antitone {d : ℕ} (ρ : DensityMatrix d) :
    Antitone (sortedSpectrum ρ) := by
  intro i j hij
  exact ρ.posSemidef.isHermitian.eigenvalues₀_antitone hij

/-- The order-α quantum Rényi entropy is the classical Rényi entropy of the spectrum. -/
noncomputable def quantumRenyi {d : ℕ} (ρ : DensityMatrix d) (α : ℝ) : ℝ :=
  renyiEntropy α (InfoTheory.Bridge.eigenvalues_probDist ρ)

/-- The sharp Rényi tail bound for an actual density matrix. The head of the spectrum
    is maximal, and the Rényi entropy uses all eigenvalues, including zero eigenvalues. -/
theorem densityMatrix_renyi_sharp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {d : ℕ} (hd : 2 ≤ d) (ρ : DensityMatrix d)
    (hu0 : 0 < 1 - sortedSpectrum ρ ⟨0, by omega⟩)
    (hu1 : 1 - sortedSpectrum ρ ⟨0, by omega⟩ < 1) :
    let u := 1 - sortedSpectrum ρ ⟨0, by omega⟩
    (vonNeumannEntropy ρ - binaryEntropy u) / u - α / (1 - α) * log2 (1 / u) <
      quantumRenyi ρ α := by
  let u := 1 - sortedSpectrum ρ ⟨0, by omega⟩
  have hsum : ∑ i : Fin d, sortedSpectrum ρ i = 1 :=
    (sum_sortedSpectrum ρ id).trans (InfoTheory.Bridge.eigenvalues_probDist ρ).sum_one
  have hhead : sortedSpectrum ρ ⟨0, by omega⟩ = 1 - u := by dsimp [u]; ring
  have h := spectral_tails_renyi_sharp hα0 hα1 hd (sortedSpectrum ρ)
    (sortedSpectrum_nonneg ρ) hsum hu0 hu1 hhead
  dsimp only at h ⊢
  rw [sum_sortedSpectrum ρ negPLogP, sum_sortedSpectrum ρ (· ^ α)] at h
  simpa only [vonNeumannEntropy, quantumRenyi, renyiEntropy, if_neg hα1.ne,
    InfoTheory.Bridge.eigenvalues_probDist] using h

/-- The eigenvalue used for the tail weight of the density-matrix bound dominates
    every other eigenvalue. -/
theorem densityMatrix_tail_head_is_max {d : ℕ} (hd : 0 < d) (ρ : DensityMatrix d) :
    ∀ i : Fin d, sortedSpectrum ρ i ≤ sortedSpectrum ρ ⟨0, hd⟩ :=
  fun i => sortedSpectrum_antitone ρ (Nat.zero_le i.val)

/-- The rank bound uses the number of nonzero eigenvalues, rather than the
    ambient dimension, even for a density matrix with a nontrivial kernel. -/
theorem densityMatrix_rank_tail {d : ℕ} (ρ : DensityMatrix d) (i : Fin d)
    (hu0 : 0 < 1 - ρ.posSemidef.isHermitian.eigenvalues i)
    (hu1 : 1 - ρ.posSemidef.isHermitian.eigenvalues i < 1) :
    let u := 1 - ρ.posSemidef.isHermitian.eigenvalues i
    vonNeumannEntropy ρ ≤ binaryEntropy u + u * log2 ((ρ.mat.rank : ℝ) - 1) ∧
      1 + (2 : ℝ) ^ ((vonNeumannEntropy ρ - binaryEntropy u) / u) ≤ (ρ.mat.rank : ℝ) := by
  classical
  let p := InfoTheory.Bridge.eigenvalues_probDist ρ
  let S := Finset.univ.filter fun j : Fin d => p.pmf j ≠ 0
  let r := Fintype.card ↥S
  let u := 1 - p.pmf i
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change u < 1 at hu1
    dsimp [u] at hu1
    exact (show 0 < p.pmf i by linarith).ne'⟩
  let head : ↥S := ⟨i, hi⟩
  have hsumS : ∑ j ∈ S, p.pmf j = 1 := by
    rw [← p.sum_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simpa [S] using hj
  have hsum : ∑ j : ↥S, p.pmf j = 1 := by
    rw [Finset.sum_coe_sort]
    exact hsumS
  have hsame : (∑ j : ↥S, negPLogP (p.pmf j)) = vonNeumannEntropy ρ := by
    rw [Finset.sum_coe_sort S (fun j : Fin d => negPLogP (p.pmf j))]
    change ∑ j ∈ S, negPLogP (p.pmf j) = ∑ j : Fin d, negPLogP (p.pmf j)
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hz : p.pmf j = 0 := by simpa [S] using hj
    simp [hz, negPLogP]
  have hrank : ρ.mat.rank = r := by
    rw [ρ.posSemidef.isHermitian.rank_eq_card_non_zero_eigs]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight fun j => by simp [S, p, InfoTheory.Bridge.eigenvalues_probDist]
  have hr : 2 ≤ r := by
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    have hnot : ¬ ∀ j : ↥S, j = head := by
      intro hj
      have huniv : (Finset.univ : Finset ↥S) = {head} := by
        ext j; simp [hj j]
      rw [huniv, Finset.sum_singleton] at hsum
      change p.pmf i = 1 at hsum
      change 0 < u at hu0
      dsimp [u] at hu0
      linarith
    push_neg at hnot
    obtain ⟨j, hj⟩ := hnot
    exact ⟨⟨j, head, hj⟩⟩
  let e : Fin r ≃ ↥S := (Fintype.equivFin _).symm
  let first : Fin r := ⟨0, by omega⟩
  let ordered : Fin r ≃ ↥S := (Equiv.swap first (e.symm head)).trans e
  have ho : ordered first = head := by simp [ordered, Equiv.swap_apply_left]
  have head_eq : p.pmf (ordered first) = 1 - u := by rw [ho]; dsimp [head, u]; ring
  have htot : (∑ j : Fin r, p.pmf (ordered j)) = 1 :=
    (ordered.sum_comp (fun j : ↥S => p.pmf j)).trans hsum
  have hs : (∑ j : Fin r, negPLogP (p.pmf (ordered j))) = vonNeumannEntropy ρ :=
    (ordered.sum_comp (fun j : ↥S => negPLogP (p.pmf j))).trans hsame
  have hb := spectral_tails_rank_lower_bound hr (fun j => p.pmf (ordered j))
    (fun j => p.nonneg _) htot hu0 hu1 head_eq
  dsimp only at hb ⊢
  rw [hs] at hb
  rw [hrank]
  exact hb

/-- The support-rank estimate of Theorem 3(2) with tail weight defined by the
    largest eigenvalue. -/
theorem densityMatrix_rank_tail_max {d : ℕ} (hd : 0 < d) (ρ : DensityMatrix d)
    (hu0 : 0 < 1 - sortedSpectrum ρ ⟨0, hd⟩)
    (hu1 : 1 - sortedSpectrum ρ ⟨0, hd⟩ < 1) :
    let u := 1 - sortedSpectrum ρ ⟨0, hd⟩
    vonNeumannEntropy ρ ≤ binaryEntropy u + u * log2 ((ρ.mat.rank : ℝ) - 1) ∧
      1 + (2 : ℝ) ^ ((vonNeumannEntropy ρ - binaryEntropy u) / u) ≤ (ρ.mat.rank : ℝ) := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let i := e (Fin.cast (Fintype.card_fin d).symm ⟨0, hd⟩)
  have hhead : ρ.posSemidef.isHermitian.eigenvalues i = sortedSpectrum ρ ⟨0, hd⟩ := by
    change ρ.posSemidef.isHermitian.eigenvalues₀ (e.symm (e _)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have h0 : 0 < 1 - ρ.posSemidef.isHermitian.eigenvalues i := by rwa [hhead]
  have h1 : 1 - ρ.posSemidef.isHermitian.eigenvalues i < 1 := by rwa [hhead]
  simpa only [hhead] using densityMatrix_rank_tail ρ i h0 h1

/-- Native Theorem 3(3) on a marginal of a four-party density matrix. -/
theorem marginal_renyi_sharp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {d : ℕ} (ρ : InfoTheory.Problems.QuantumEntropyConeFourParty.FourPartyState d)
    (T : Finset (Fin 4)) (hT : 2 ≤ Fintype.card (↥T → Fin d))
    (hu0 : 0 < 1 - sortedSpectrum
      (InfoTheory.Known.Certificates.QuantumEntropyConeFourParty.marginalState ρ T) ⟨0, by omega⟩)
    (hu1 : 1 - sortedSpectrum
      (InfoTheory.Known.Certificates.QuantumEntropyConeFourParty.marginalState ρ T) ⟨0, by omega⟩ < 1) :
    let ρT := InfoTheory.Known.Certificates.QuantumEntropyConeFourParty.marginalState ρ T
    let u := 1 - sortedSpectrum ρT ⟨0, by omega⟩
    (InfoTheory.Problems.QuantumEntropyConeFourParty.quantumEntropyVec ρ T - binaryEntropy u) / u -
        α / (1 - α) * log2 (1 / u) < quantumRenyi ρT α := by
  rw [InfoTheory.Known.Certificates.QuantumEntropyConeFourParty.quantumEntropyVec_eq_vonNeumannEntropy]
  exact densityMatrix_renyi_sharp hα0 hα1 hT _ hu0 hu1

/-- **Theorem 3(3) sharp divergence (`MATCH`):**
    Directly from the sharp lower bound~\eqref{eq:renyi-tail}, along any sequence with
    $\varepsilon_n \in (0, 1)$, $\varepsilon_n \to 0^+$, and $s_n \to h_T > 0$,
    $S_\alpha(\rho_{n,T}) \to +\infty$ (growing at least as $(h_T - o(1))/\varepsilon_n$). -/
theorem spectral_tails_renyi_divergence_sharp {α hT : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hhT : 0 < hT)
    (ε s Sα : ℕ → ℝ)
    (hε_pos : ∀ n, 0 < ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hs_tendsto : Tendsto s atTop (𝓝 hT))
    (hsharp : ∀ᶠ n in atTop,
      (s n - binaryEntropy (ε n)) / ε n - (α / (1 - α)) * log2 (1 / ε n) ≤ Sα n) :
    Tendsto Sα atTop atTop := by
  have h1α : 0 < 1 - α := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Show binaryEntropy (ε n) → 0 and ε n * log2 (1 / ε n) → 0
  have hεlog_zero : Tendsto (fun n => ε n * log2 (1 / ε n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set η : ℝ := min (1 / 2) ((δ * Real.log 2 / 4) ^ 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) η hη_pos
    refine ⟨N, fun n hn => ?_⟩
    have hεlt : ε n < η := by
      have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at this; exact this
    have hε1 : ε n < 1 := lt_of_lt_of_le hεlt (le_trans (min_le_left _ _) (by norm_num))
    have hnonneg : 0 ≤ ε n * log2 (1 / ε n) := by
      apply mul_nonneg (hε_pos n).le
      unfold log2
      exact div_nonneg (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hε_pos n)).mpr hε1.le)) hlog2.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have hsx : 0 < Real.sqrt (ε n) := Real.sqrt_pos.mpr (hε_pos n)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsx)
    rw [Real.log_inv, Real.log_sqrt (hε_pos n).le] at hlog
    have hmul : ε n * (-Real.log (ε n)) ≤ 2 * Real.sqrt (ε n) := by
      have h1 : -Real.log (ε n) ≤ 2 / Real.sqrt (ε n) := by rw [div_eq_mul_inv]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (hε_pos n).le
      have hcalc : ε n * (2 / Real.sqrt (ε n)) = 2 * Real.sqrt (ε n) := by
        have : Real.sqrt (ε n) * Real.sqrt (ε n) = ε n := Real.mul_self_sqrt (hε_pos n).le
        field_simp [hsx.ne']; nlinarith
      linarith
    have hbound : ε n * log2 (1 / ε n) ≤ 2 * Real.sqrt (ε n) / Real.log 2 := by
      unfold log2; rw [one_div, Real.log_inv]
      have hlhs : ε n * (-Real.log (ε n) / Real.log 2) = (ε n * (-Real.log (ε n))) / Real.log 2 := by ring
      rw [hlhs]; exact div_le_div_of_nonneg_right hmul hlog2.le
    have hsq_le : Real.sqrt (ε n) ≤ δ * Real.log 2 / 4 := by
      have h1 : ε n ≤ (δ * Real.log 2 / 4) ^ 2 := le_trans hεlt.le (min_le_right _ _)
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hfin : 2 * Real.sqrt (ε n) / Real.log 2 ≤ δ / 2 := by
      rw [div_le_iff₀ hlog2]
      have := mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    linarith
  have hbin_zero : Tendsto (fun n => binaryEntropy (ε n)) atTop (𝓝 0) := by
    have hlead : Tendsto (fun n => negPLogP (1 - ε n)) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun x => -x * (Real.log x / Real.log 2)) 1 := by
        fun_prop (disch := norm_num)
      have h1 : Tendsto (fun n => 1 - ε n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hε_tendsto
      have hlim : Tendsto (fun n => -(1 - ε n) * (Real.log (1 - ε n) / Real.log 2)) atTop (𝓝 0) := by
        have hc : Tendsto (fun n => -(1 - ε n) * (Real.log (1 - ε n) / Real.log 2)) atTop
            (𝓝 (-1 * (Real.log 1 / Real.log 2))) := hcont.tendsto.comp h1
        simpa [Real.log_one] using hc
      refine hlim.congr' ?_
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) (1 / 2) (by norm_num)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hε_lt : ε n < 1 / 2 := by
        have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at this; exact this
      unfold negPLogP log2; rw [if_neg (by linarith)]
    have heq : (fun n => binaryEntropy (ε n)) =
        (fun n => ε n * log2 (1 / ε n) + negPLogP (1 - ε n)) := by
      funext n; unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr (hε_pos n)), one_div, Real.log_inv]; ring
    rw [heq]; simpa using hεlog_zero.add hlead
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs_ev : ∀ᶠ n in atTop, hT / 2 ≤ s n := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs_tendsto) (hT / 2) (by linarith)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
      have := hN n hn; rw [Real.dist_eq, abs_lt] at this; linarith⟩
  have hbin_ev : ∀ᶠ n in atTop, binaryEntropy (ε n) ≤ hT / 8 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbin_zero) (hT / 8) (by linarith)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
      have := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at this; linarith⟩
  have hlog_ev : ∀ᶠ n in atTop, (α / (1 - α)) * (ε n * log2 (1 / ε n)) ≤ hT / 8 := by
    have hlim : Tendsto (fun n => (α / (1 - α)) * (ε n * log2 (1 / ε n))) atTop (𝓝 0) := by
      simpa using hεlog_zero.const_mul (α / (1 - α))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (hT / 8) (by linarith)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
      have := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at this; linarith⟩
  have hε_small : ∀ᶠ n in atTop, ε n ≤ hT / (4 * M') := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) (hT / (4 * M')) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
      have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at this; exact this.le⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hsharp.and (hs_ev.and (hbin_ev.and (hlog_ev.and hε_small))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hsh, hsn, hbn, hln, hεn⟩ := hN n hn
  have hnum : hT / 4 ≤ (s n - binaryEntropy (ε n)) - (α / (1 - α)) * (ε n * log2 (1 / ε n)) := by
    linarith
  have hdiv : hT / (4 * ε n) ≤ Sα n := by
    have h1 := div_le_div_of_nonneg_right hnum (hε_pos n).le
    have heq : ((s n - binaryEntropy (ε n)) - (α / (1 - α)) * (ε n * log2 (1 / ε n))) / ε n =
        (s n - binaryEntropy (ε n)) / ε n - (α / (1 - α)) * log2 (1 / ε n) := by
      field_simp [(hε_pos n).ne']
    rw [heq] at h1
    have h2 : hT / 4 / ε n = hT / (4 * ε n) := by ring
    linarith
  have hM'_le : M' ≤ hT / (4 * ε n) := by
    have h4ε : 0 < 4 * ε n := mul_pos (by norm_num) (hε_pos n)
    rw [le_div_iff₀ h4ε]
    have := mul_le_mul_of_nonneg_left hεn (by positivity : (0 : ℝ) ≤ 4 * M')
    have hcalc : 4 * M' * (hT / (4 * M')) = hT := by field_simp [hM'.ne']
    linarith
  exact le_trans (le_max_left _ _) (le_trans hM'_le hdiv)

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
