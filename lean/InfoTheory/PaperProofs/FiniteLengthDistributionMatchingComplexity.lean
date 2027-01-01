import InfoTheory.Bridge.Coding
import InfoTheory.External.ProbabilityApproximation.FiniteProduct
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Prefix
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Barriers
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Window
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Codec
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Dual
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Huffman
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Lattice
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Arithmetic
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Concentration
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Locality
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Clusters
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Unique
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Degree
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Dispersion
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Histogram
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Frontier
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Shell
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Geometry
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Achieve
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Circuits
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.CircuitBounds
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Routing
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Assembly
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Residue
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.ErrorBudget
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.RateLaws
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Blocks
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Switches
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Radix
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Laplace
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Tilt
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.BitLaw
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.DyadicTree
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.HSPMComplete
import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.ZeroRateLoss

/-!
# Finite-length distribution matching

Partial formalization. The standalone lemmas, finite-alphabet shell rate frontier, locality converses,
variable-to-fixed master formula and one-to-many dispersion converse are developed
using base-two information. Neither uniform circuit synthesis nor all the claimed
asymptotic results are established here. See the statement-level comparison in REVIEW.
-/

namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity
noncomputable section
open Real Finset Filter Topology
variable {α : Type*} [Fintype α]

namespace Dual

/-- Every feasible one-to-one length assignment has a prefix-free
realization on its used outputs, with exactly those lengths. -/
theorem realize (l : α → Option ℕ) (hk : ∑ i, mass (l i) = 1) :
    ∃ c : {i // (l i).isSome} → List Bool,
      Function.Injective c ∧
      InformationTheory.IsPrefixFree ((univ.image c : Finset (List Bool)) : Set (List Bool)) ∧
      ∀ i, some (c i).length = l i.val := by
  let L := fun i : {i // (l i).isSome} => (l i.val).get i.property
  have he (i) : some (L i) = l i.val := Option.some_get _
  have h : ∑ i, (1/(Fintype.card Bool:ℝ))^(L i) ≤ 1 := by
    have h' (i) : (1/(Fintype.card Bool:ℝ))^(L i) = mass (l i.val) := by
      rw [← he i,Fintype.card_bool,Nat.cast_ofNat,mass,rpow_neg (by norm_num),
        rpow_natCast,one_div,inv_pow]
    simp_rw [h']
    refine le_trans ?_ hk.le
    rw [← Finset.sum_subtype (univ.filter fun i => (l i).isSome)
      (p := fun i => (l i).isSome) (by intro i;simp) (fun i => mass (l i))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
      cases h : l i <;> rw [mass]; positivity
  obtain ⟨c,hc,hpf,hc'⟩ := InfoTheory.Bridge.exists_prefixFree_code_of_kraft L h
  exact ⟨c,hc,hpf,fun i => (congrArg some (hc' i)).trans (he i)⟩


/-- Positive finite lengths as in the one-to-one v2f model. -/
def positiveOptimal (P : α → ℝ) :=
  sInf {D | ∃ l : α → Option ℕ, ∑ i, mass (l i) = 1 ∧
    (∀ i, l i ≠ some 0) ∧ divergence (mass ∘ l) P = D}

/-- Every admissible assignment containing length zero is a point mass.
Such assignments cannot improve the reverse optimum once all target atoms
are at most one eighth. -/
theorem positive_eq {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hm : ∀ x, P x ≤ 1/8) : positiveOptimal P = optimal P := by
  classical
  have hzero (l : α → Option ℕ) (hl : ∑ i, mass (l i) = 1)
      (i : α) (hi : l i = some 0) : 3 ≤ divergence (mass ∘ l) P := by
    have he : mass (l i) = 1 := by simp [hi,mass]
    have h₀ (j : α) (hji : j ≠ i) : mass (l j) = 0 := by
      have hn (a : α) : 0 ≤ mass (l a) := by cases l a <;> rw [mass]; positivity
      have hh := single_le_sum (f := fun a => mass (l a)) (fun a _ => hn a)
        (mem_erase.mpr ⟨hji,mem_univ j⟩)
      have he' := sum_erase_add _ (fun a => mass (l a)) (mem_univ i)
      exact le_antisymm (by linarith) (hn j)
    unfold divergence
    simp only [Function.comp_apply]
    rw [sum_eq_single i,he,one_mul]
    · have hh : (2:ℝ)^(3:ℝ) ≤ 1/P i := by
        rw [le_div_iff₀ (hp i)]
        norm_num
        linarith [hm i]
      simpa only [logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)]
        using logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hh
    · intro j _ hji
      rw [h₀ j hji,zero_mul]
    · simp
  obtain ⟨t,ht,l,hl,hd⟩ := near_dual hp hs (by norm_num) hm
  have hd' : divergence (mass ∘ l) P < 3 := by
    have h := sum_nonpos (s := univ) (fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hp i).le (phi_neg (phase (P i)) (1+t)).le)
    unfold objective at hd
    linarith [ht.2]
  have hn : ∀ i, l i ≠ some 0 := fun i hi => hd'.not_ge (hzero l hl i hi)
  let U := {D | ∃ l : α → Option ℕ, ∑ i, mass (l i) = 1 ∧ divergence (mass ∘ l) P = D}
  let V := {D | ∃ l : α → Option ℕ, ∑ i, mass (l i) = 1 ∧
    (∀ i, l i ≠ some 0) ∧ divergence (mass ∘ l) P = D}
  have hsub : V ⊆ U := by
    rintro D ⟨f,hf,_,he⟩
    exact ⟨f,hf,he⟩
  have hu : BddBelow U := by
    refine ⟨objective P 0,?_⟩
    rintro D ⟨f,hf,rfl⟩
    exact kraft_dual P hp f hf (1+0)
  have hv : divergence (mass ∘ l) P ∈ V := ⟨l,hl,hn,rfl⟩
  change sInf V = sInf U
  refine le_antisymm (le_csInf ⟨_,hsub hv⟩ ?_) (le_csInf ⟨_,hv⟩ (fun _ h => csInf_le hu (hsub h)))
  rintro D ⟨f,hf,rfl⟩
  by_cases h : ∀ i, f i ≠ some 0
  · exact csInf_le (hu.mono hsub) (show divergence (mass ∘ f) P ∈ V from ⟨f,hf,h,rfl⟩)
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (csInf_le (hu.mono hsub) hv).trans (hd'.le.trans (hzero f hf i hi))

open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

theorem positive_eventually {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hm : ∀ x, P x ≤ p) :
    ∀ᶠ n : ℕ in atTop, positiveOptimal (joint P n) = optimal (joint P n) := by
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hp₀ hp₁).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))] with n hn
  apply positive_eq (joint_pos hp n) (joint_sum hs n)
  intro x
  refine le_trans ?_ hn.le
  simpa [joint] using Finset.prod_le_prod₀ (s := univ) (f := fun i => P (x i))
    (g := fun _ => p) (fun i _ => (hp _).le) (fun i _ => hm _)

theorem positive_lattice_law {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hm : ∀ x, P x ≤ p)
    {q : ℕ} (hq : 0 < q) {a ρ : ℝ} (hy : Lattice (info P) q a)
    (hρ : 0 ≤ ρ) (hr : Contract P (info P) q ρ) :
    ∀ᶠ n : ℕ in atTop,
      |positiveOptimal (joint P n) - curve q (origin q n a)| ≤ 4*q*ρ^n + 3*p^n := by
  filter_upwards [positive_eventually hp hs hp₀ hp₁ hm] with n hn
  rw [hn]
  exact lattice_law hp hs hp₀ hm hq hy hρ hr n

theorem positive_nonarithmetic_limit {P : α → ℝ} (hp : ∀ x, 0 < P x)
    (hs : ∑ x, P x = 1) (h : NonArithmetic (info P)) :
    Tendsto (fun n => positiveOptimal (joint P n)) atTop (𝓝 reverse) := by
  obtain ⟨p,hp₀,hp₁,hm⟩ := max_atom hp hs h
  apply (nonarithmetic_limit hp hs h).congr'
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hp₀.le hp₁).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))] with n hn
  exact (positive_eq (joint_pos hp n) (joint_sum hs n) (fun x => (hm n x).trans hn.le)).symm

end Dual

namespace Finite

theorem real_cdf {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) : ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (k : ℝ), 0 < n →
      |(∑ x ∈ univ.filter (fun x => total (info P) n x < k), joint P n x) -
        gaussian ((k-n*entropy P)/√(n*dispersion P))| ≤ B/√(n:ℝ) := by
  let p : InfoTheory.ProbDist α := ⟨P,fun x => (hp x).le,hs⟩
  let Y := fun x => info P x - entropy P
  let T := ∑ x, P x * |Y x|^3
  have hT : 0 ≤ T := sum_nonneg fun x _ => mul_nonneg (hp x).le (by positivity)
  have hmean : ∑ x, p.pmf x * Y x = 0 := by
    change ∑ x, P x * (info P x - entropy P) = 0
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
    exact sub_self _
  refine ⟨30*T/√(dispersion P)^3+1,by positivity,fun n k hn => ?_⟩
  have h := InfoTheory.External.ProbabilityApproximation.finite_product_left_cdf_bound
    p Y hmean n hn hv ((k-n*entropy P)/√(n*dispersion P))
  have h₀ (x : Fin n → α) :
      (∑ i, Y (x i))/√(n*dispersion P) < (k-n*entropy P)/√(n*dispersion P) ↔
      total (info P) n x < (k:ℝ) := by
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    simp [Y,total,sum_sub_distrib]
  change |(∑ x, if (∑ i, Y (x i))/√(n*dispersion P) < (k-n*entropy P)/√(n*dispersion P) then
      joint P n x else 0) - gaussian ((k-n*entropy P)/√(n*dispersion P))| ≤ 30*(n*T)/√(n*dispersion P)^3 at h
  simp_rw [h₀,← sum_filter] at h
  have he : 30*(n*T)/√(n*dispersion P)^3 = (30*T/√(dispersion P)^3)/√n := by
    rw [sqrt_mul (by positivity)]
    field_simp
    rw [sq_sqrt (by positivity),mul_comm _ T]
  rw [he] at h
  rw [add_div]
  exact h.trans (le_add_of_nonneg_right (by positivity))

theorem strict_cdf {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) : GaussianControl P := by
  obtain ⟨C,hC,h⟩ := real_cdf hp hs hv
  refine ⟨C,hC,fun n k hn => ?_⟩
  unfold highMass zscore
  linarith [(abs_le.mp (h n k hn)).1]


namespace HSPM
open ProbabilityTheory MeasureTheory
open scoped Classical

theorem phi_eq (x : ℝ) : Phi x = gaussian x := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact (measureReal_congr Iio_ae_eq_Iic).symm

/-- A constant spectral backoff buys enough probability slack to absorb
finite-precision losses in total variation. -/
theorem gaussian_gate {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) (β : ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (W : Finset (α → Fin (n+1))) (m E : (α → Fin (n+1)) → ℕ)
      (B z : ℕ) (H T : ℝ),
    (∀ x : Fin n → α, (∀ a, |(counts x a:ℝ)-n*P a| ≤ 4*√(n*log n)) → typeOf x ∈ W) →
    1 ≤ H → (∀ j ∈ W, m j ≤ 2^B) →
    (∀ j ∈ W, ((fiber typeOf j).card:ℝ) ≤ H*(m j:ℝ)*2^E j) →
    T = n*entropy P - (β+u/√n)*√(n*dispersion P) →
    ((n:ℝ)+1)^Fintype.card α * (H*2^B*2^z) * (2:ℝ)^(-T) ≤ 1/√n →
    Phi β + 1/√n ≤ ∑ i ∈ W.filter (fun j => z ≤ E j), bucket typeOf (joint P n) i := by
  obtain ⟨C,hC,h⟩ := real_cdf hp hs hv
  obtain ⟨c,hc,hc'⟩ := gaussian_step β
  let u := (2*Fintype.card α+C+2)/c
  have hu : 0 < u := by unfold u;positivity
  refine ⟨u,hu,?_⟩
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop u),hl]
    with n hn h₀ h₁
  intro W m E B z H T hw hH hb hr hT he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hns : 0 < √(n:ℝ) := by positivity
  have hg := log_nonneg hn'
  have hD : 4*log n ≤ n := by
    have : log n/(n:ℝ) < 1/4 := h₁
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  have hg' := gate hp hs hg hn hD W m E hw hH hb hr z T
  have hx : exp (-4*log n) ≤ 1/√(n:ℝ) := by
    rw [←le_log_iff_exp_le (by positivity),log_div (by norm_num) hns.ne',
      log_one,log_sqrt (by positivity)]
    linarith
  have hx' : (Fintype.card α:ℝ)*(2*exp (-4*log n)) ≤ 2*Fintype.card α/√n := by
    convert mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ Fintype.card α*2 by positivity) using 1 <;> ring
  have hs' := hc' (β+u/√n) (by linarith [div_pos hu hns])
  rw [add_sub_cancel_left,min_eq_left ((div_le_one hns).mpr h₀),
    ←mul_div_assoc,show c*u=2*Fintype.card α+C+2 by unfold u;field_simp] at hs'
  have hh := (abs_le.mp (h n T hn)).2
  have hq : (T-n*entropy P)/√(n*dispersion P) = -(β+u/√n) := by
    rw [hT,div_eq_iff (by positivity)]
    ring
  rw [hq,reflection,phi_eq] at hh
  rw [phi_eq]
  rw [add_div,add_div] at hs'
  linarith! only [hg',hx',hs',hh,he,show 2/√(n:ℝ)=1/√n+1/√n by ring]

end HSPM

/-- The statistical fixed-tolerance conclusion of Theorem 8(b). -/
theorem fixed_rate {M : ℕ} {P : Fin M → ℝ} (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (β : ℝ) (hp₀ : 0 < Phi β) (hp₁ : Phi β < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
      HSPMComplete.Achieves P n k (-logb 2 (Phi β)) (1-Phi β) ∧
      |n*entropy P-k-β*√(n*dispersion P)| ≤ K*log n :=
  HSPMComplete.fixed_rate_aux hp hs hv (real_cdf hp hs hv) HSPM.phi_eq β hp₀ hp₁


/-- Nonasymptotic tilted tail and excess bounds for any finite product law,
including when the sum has lattice support. Centering and normalization use
the tilted law. Its log normalizer is Λ. -/
theorem tilted_tail {P Q Y : α → ℝ} {δ Λ μ : ℝ} (hδ : 0 < δ)
    (hq : ∀ x, 0 < Q x) (hs : ∑ x, Q x = 1)
    (htilt : ∀ x, Q x = P x * exp (δ*Y x-Λ))
    (hm : ∑ x, Q x*Y x = μ)
    (hv : 0 < ∑ x, Q x*(Y x-μ)^2)
    {n : ℕ} (hn : 0 < n) (T : ℝ) :
    let s := √(n * ∑ x, Q x*(Y x-μ)^2)
    let a := (T-n*μ)/s
    let b := δ*s
    let K := exp (n*Λ-δ*T)
    let ε := 30 * (n * ∑ x, Q x*|Y x-μ|^3) / s^3
    let p := ∑ w, if 0 ≤ total Y n w-T then joint P n w else 0
    K*(Laplace.density/b*(1-a^2-6/b^2)-2*ε) ≤ p ∧
    p ≤ K*(Laplace.density/b+2*ε) ∧
    (∑ w, joint P n w * max (total Y n w-T) 0) ≤
      K*s*(2/b*(Laplace.density/(b/2)+2*ε)) := by
  intro s a b K ε p
  let f := fun x => Y x-μ
  let U := fun w : Fin n → α => total f n w/s
  let q : InfoTheory.ProbDist α := ⟨Q,fun x => (hq x).le,hs⟩
  have hmean : ∑ x, q.pmf x*f x = 0 := by
    change ∑ x, Q x*(Y x-μ) = 0
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,hm,hs,one_mul,sub_self]
  have ha : Laplace.Approx (joint Q n) U ε := fun t =>
    InfoTheory.External.ProbabilityApproximation.finite_product_left_cdf_bound
      q f hmean n hn hv t
  have hs' : 0 < s := by unfold s; positivity
  have hb : 0 < b := mul_pos hδ hs'
  apply Laplace.untilt (T := fun w => total Y n w-T) ha
    (fun w => (joint_pos hq n w).le) a b s K hb hs' (exp_pos _)
  · intro w
    have he : total f n w = total Y n w-n*μ := by simp [total,f,sum_sub_distrib]
    unfold U a
    rw [he]
    field_simp; ring
  intro w
  have he : joint Q n w = joint P n w * exp (δ*total Y n w-n*Λ) := by
    simp [joint,htilt,prod_mul_distrib,← Real.exp_sum,sum_sub_distrib,← mul_sum,total]
  have h' : b*(U w-a) = δ*(total Y n w-T) := by
    have he' : total f n w = total Y n w-n*μ := by simp [total,f,sum_sub_distrib]
    unfold b U a
    rw [he']
    field_simp; ring
  rw [he,h']
  unfold K
  rw [mul_assoc,← exp_add,← mul_assoc,mul_comm (exp _),mul_assoc,← exp_add]
  ring_nf
  simp


/-- Uniform Gaussian moderate deviations for a standardized bounded finite
law. With y comparable to √(log n), the condition holds eventually and the
relative probability error is O(1/log n). The second bound is for the
standardized positive excess. -/
theorem moderate_tail {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hm : ∑ x,P x*Y x = 0) (hv : ∑ x,P x*(Y x)^2 = 1)
    {M y : ℝ} (hM : 1 ≤ M) (hY : ∀ x, |Y x| ≤ M) (hy : 1 ≤ y)
    {n : ℕ} (hn : 0 < n) (hlarge : Laplace.margin M*y^5 ≤ √n)
    {u : ℝ} (hshift : |u| *y^3 ≤ √n/4) :
    let r := √(n:ℝ)
    let p := ∑ w, if 0 ≤ total Y n w-(r*y+u) then joint P n w else 0
    let e := ∑ w, joint P n w * max (total Y n w-(r*y+u)) 0
    |y*exp (y^2/2)*p-Laplace.density| *y^2 ≤ 104*Laplace.density+16 ∧
    exp (y^2/2)*(e/r)*y^2 ≤ 16*Laplace.density+8 := by
  intro r p e
  have hr : 0 < r := by unfold r;positivity
  have hr' : r^2 = n := sq_sqrt (by positivity)
  have hd : 0 < y/r := by positivity
  let Q := Laplace.law P Y (y/r)
  let μ := ∑ x,Q x*Y x
  let V := ∑ x,Q x*(Y x-μ)^2
  let T := ∑ x,Q x*|Y x-μ|^3
  let Λ := log (Laplace.normZ P Y (y/r))
  obtain ⟨hq,hq',hQ,hΛ,hμ,hv₁,hv₂,hv₃,ht⟩ :=
    Laplace.stats hp hs hm hv hd.le hY hM (Laplace.small hM hy hr hlarge).1
  have hV : 0 < V := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hv₂
  have hT : 0 ≤ T := sum_nonneg fun x _ => mul_nonneg (hq x).le (by positivity)
  obtain ⟨hσ,hσ',hε,ha,hσ₀,hK⟩ := Laplace.scaling hshift hM hy hr hlarge hΛ hμ hv₁ hv₂ hv₃ ht
  have hb := tilted_tail hd hq hq' hQ (show ∑ x, Q x*Y x = μ from rfl) hV hn (r*y+u)
  dsimp only at hb
  have heq : √(n*V) = r*√V := sqrt_mul (by positivity) _
  change exp (n*Λ-y/r*(r*y+u))*(Laplace.density/(y/r*√(n*V))*
      (1-((r*y+u-n*μ)/√(n*V))^2-6/(y/r*√(n*V))^2)-2*(30*(n*T)/√(n*V)^3)) ≤ p ∧
    p ≤ exp (n*Λ-y/r*(r*y+u))*(Laplace.density/(y/r*√(n*V))+2*(30*(n*T)/√(n*V)^3)) ∧
    e ≤ exp (n*Λ-y/r*(r*y+u))*√(n*V)*(2/(y/r*√(n*V))*
      (Laplace.density/(y/r*√(n*V)/2)+2*(30*(n*T)/√(n*V)^3))) at hb
  rw [heq,← hr'] at hb
  exact Laplace.normalize hy hσ hσ' (show y/r*(r*√V) = y*√V by field_simp)
    (show 0 ≤ 30*(r^2*T)/(r*√V)^3 by positivity) hε ha hσ₀ (exp_pos _) (exp_pos _)
    hK hr hb.1 hb.2.1 hb.2.2

/-- Scalar estimates in the original units. The bounded shift may absorb
a whole block of freely resampled symbols and an extra unit for ties. -/
theorem shifted_score {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {M y μ σ : ℝ} (hM : 1 ≤ M) (hy : 1 ≤ y) (hσ : 0 < σ)
    (hm : ∑ x,P x*((Y x-μ)/σ) = 0) (hv : ∑ x,P x*((Y x-μ)/σ)^2 = 1)
    (hY : ∀ x, |(Y x-μ)/σ| ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : Laplace.margin M*y^5 ≤ √n)
    {u : ℝ} (hshift : |u| *y^3 ≤ √n*σ/4) :
    let r := √(n:ℝ)
    let T := n*μ+σ*r*y+u
    let p := meanScore P Y n (fun s => if T ≤ s then 1 else 0)
    let e := meanScore P Y n (fun s => max (s-T) 0)
    |y*exp (y^2/2)*p-Laplace.density| *y^2 ≤ 104*Laplace.density+16 ∧
    exp (y^2/2)*(e/(σ*r))*y^2 ≤ 16*Laplace.density+8 := by
  intro r T p e
  let Z := fun x => (Y x-μ)/σ
  have hu : |u/σ| *y^3 ≤ √n/4 := by
    rw [abs_div,abs_of_pos hσ]
    field_simp
    linarith
  have ht := moderate_tail (Y := Z) hp hs hm hv hM hY hy hn hlarge hu
  have he (w) : total Z n w-(r*y+u/σ) = (total Y n w-T)/σ := by
    simp only [total,Z,T,← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  have h₁ : (∑ w, if 0 ≤ total Z n w-(r*y+u/σ) then joint P n w else 0) = p := by
    refine sum_congr rfl fun w _ => ?_
    simp only [he,le_div_iff₀ hσ,zero_mul,sub_nonneg,mul_ite,mul_one,mul_zero]
  have h₂ : (∑ w, joint P n w * max (total Z n w-(r*y+u/σ)) 0) = e/σ := by
    unfold e meanScore
    rw [sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [he,mul_div_assoc, ← max_div_div_right hσ.le,zero_div]
  dsimp only at ht
  rw [h₁,h₂,← div_mul_eq_div_div] at ht
  exact ht

/-- Joint estimate with fractional ties, in the original units. Take m as
the untouched prefix length and l as the resampled suffix length. -/
theorem residue_tail {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {M y μ σ : ℝ} (hM : 1 ≤ M) (hy : 1 ≤ y) (hσ : 0 < σ)
    (hm : ∑ x,P x*((Y x-μ)/σ) = 0) (hv : ∑ x,P x*((Y x-μ)/σ)^2 = 1)
    (hY : ∀ x, |(Y x-μ)/σ| ≤ M)
    {q m l : ℕ} {a ρ D : ℝ}
    (hq : 0 < q) (hlat : Lattice Y q a) (hρ : 0 ≤ ρ) (hr : Contract P Y q ρ)
    (hd : ∀ x z, Y x-Y z ≤ D) (hD : 0 ≤ D)
    (hn : 0 < m+l) (hlarge : Laplace.margin M*y^5 ≤ √(m+l:ℕ))
    (hshift : (l*D+1)*y^3 ≤ √(m+l:ℕ)*σ/4) (hmix : ρ^l ≤ 1/q) (hsmall : ρ^l*y^2 ≤ 1)
    (u : ℝ) (hu : ∃ z : ℤ, q*(u-origin q (m+l) a) = (z:ℝ))
    (w : (Fin (m+l) → α) → ℝ) :
    let n := m+l
    let r := √(n:ℝ)
    let T := n*μ+σ*r*y
    let S := total Y n
    let A := ∑ x, joint P n x*(mark u (S x)*w x)
    let J := ∑ x, joint P n x*(mark u (S x)*(w x*(S x-n*μ)))
    (∀ x, (if T < S x then (1:ℝ) else 0) ≤ w x ∧
        w x ≤ (if T ≤ S x then 1 else 0)) →
    |y*exp (y^2/2)*A-Laplace.density/q| *y^2 ≤ 209*Laplace.density+32 ∧
    0 ≤ J-σ*r*y*A ∧
    exp (y^2/2)*((J-σ*r*y*A)/(σ*r))*y^2 ≤ 32*Laplace.density+16 := by
  intro n r T S A J hw
  have hl := (shifted_score hp hs hM hy hσ hm hv hY hn hlarge (u := l*D+1) (by rw [abs_of_nonneg (by positivity)]; exact hshift)).1
  have hu' := shifted_score hp hs hM hy hσ hm hv hY hn hlarge (u := -(l*D)) (by
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (show 0 ≤ y^3 by positivity)) hshift)
  obtain ⟨lo,hi,nn,he⟩ := tied_tail hp hs hq hlat hρ hr hd m l u hu T (n*μ) w hw
  have hT : T-n*μ = σ*r*y := by unfold T;ring
  rw [hT] at nn he
  let p := meanScore P Y n (fun s => if T+(l*D+1) ≤ s then 1 else 0)
  let p' := meanScore P Y n (fun s => if T+ -(l*D) ≤ s then 1 else 0)
  let e := meanScore P Y n (fun s => max (s-(T+ -(l*D))) 0)
  have hq' : (1:ℝ)/q ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (show (1:ℝ) ≤ q by exact_mod_cast hq) |>.trans_eq (by norm_num)
  have h₀ : 0 ≤ (1:ℝ)/q-ρ^l := sub_nonneg.mpr hmix
  have h₁ : (1:ℝ)/q+ρ^l ≤ 2 := by linarith
  have h₂ : p*(1/q-ρ^l) ≤ A := by
    apply le_trans _ lo
    apply mul_le_mul_of_nonneg_right _ h₀
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (joint_pos hp _ x).le
    dsimp only [n]
    split_ifs <;> norm_num; linarith
  have h₃ : A ≤ p'*(1/q+ρ^l) := by
    apply le_trans hi
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (joint_pos hp _ x).le
    dsimp only [n]
    split_ifs <;> norm_num; linarith
  have h₄ : J-σ*r*y*A ≤ e*(1/q+ρ^l) := by
    apply le_trans he
    unfold e meanScore
    simp only [n,show ∀ s : ℝ, s-(T+ -(l*D)) = s+l*D-T from fun s => by ring,le_refl]
  let L := exp (y^2/2)
  have hL : 0 < L := exp_pos _
  have hd' := Laplace.density_pos
  have h₅ : |y*L*p-Laplace.density| *y^2 ≤ 104*Laplace.density+16 := hl
  have h₆ : |y*L*p'-Laplace.density| *y^2 ≤ 104*Laplace.density+16 := hu'.1
  have h₇ : L*(e/(σ*r))*y^2 ≤ 16*Laplace.density+8 := hu'.2
  rw [← abs_of_nonneg (sq_nonneg y),←abs_mul,abs_le] at h₅ h₆
  refine ⟨?_,nn,?_⟩
  · change |y*L*A-Laplace.density/q| *y^2 ≤ _
    rw [← abs_of_nonneg (sq_nonneg y),←abs_mul,abs_le,div_eq_mul_one_div]
    have h₈ := mul_le_mul_of_nonneg_left hsmall hd'.le
    have h₉ : 0 ≤ ρ^l := by positivity
    constructor
    · have ht := mul_le_mul_of_nonneg_right h₅.1 h₀
      have hu'' := mul_le_mul_of_nonneg_left (show 1/(q:ℝ)-ρ^l ≤ 2 by linarith)
        (show 0 ≤ 104*Laplace.density+16 by positivity)
      linarith only [ht,hu'',h₈,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ y^3*L by positivity)]
    have ht := mul_le_mul_of_nonneg_right h₆.2 (show 0 ≤ 1/(q:ℝ)+ρ^l by positivity)
    have hu'' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 104*Laplace.density+16 by positivity)
    linarith only [ht,hu'',h₈,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ y^3*L by positivity)]
  have hr' : 0 < r := by unfold r n; positivity
  calc
    _ ≤ L*((e*(1/q+ρ^l))/(σ*r))*y^2 := by unfold L; gcongr
    _ = L*(e/(σ*r))*y^2*(1/q+ρ^l) := by ring
    _ ≤ (16*Laplace.density+8)*2 := by
      exact mul_le_mul h₇ h₁ (by positivity) (by positivity)
    _ = _ := by ring

theorem dispersion_converse {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ Q : (Fin n → α) → ℝ,
      (∀ x, 0 ≤ Q x) → ∑ x, Q x = 1 → Decodes Q k →
      (∀ ε : ℝ, 0 ≤ ε → Phi β = (2:ℝ)^(-ε) → kl Q (joint P n) ≤ ε →
        LossBound P n k β (C*log n)) ∧
      (∀ δ : ℝ, Phi β = 1-δ → tv Q (joint P n) ≤ δ → LossBound P n k β C) :=
  second_order hp hs hv (strict_cdf hp hs hv) β

theorem vanishing_converse {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) (k : ℕ → ℕ) (Q : ∀ n, (Fin n → α) → ℝ)
    (hq : ∀ᶠ n in atTop, (∀ x, 0 ≤ Q n x) ∧ ∑ x, Q n x = 1 ∧ Decodes (Q n) (k n))
    (hz : Tendsto (fun n => kl (Q n) (joint P n)) atTop (𝓝 0) ∨
      Tendsto (fun n => tv (Q n) (joint P n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => √(n:ℝ)*(entropy P - k n/(n:ℝ))) atTop atTop :=
  vanishing hp hs hv (strict_cdf hp hs hv) k Q hq hz

end Finite
end
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity

open Lean InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity in
set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        if ci matches .thmInfo _ | .axiomInfo _ then
          count := count + 1
          for ax in ← collectAxioms ci.name do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "{ci.name} depends on {ax}"
  unless modules == 35 && count > 0 do
    throwError "Expected 35 support modules, found {modules} and {count} results"
  for result in #[``Dual.realize, ``Dual.positive_eq, ``Dual.positive_eventually,
      ``Dual.positive_lattice_law, ``Dual.positive_nonarithmetic_limit,
      ``Finite.real_cdf, ``Finite.strict_cdf, ``Finite.HSPM.phi_eq, ``Finite.HSPM.gaussian_gate,
      ``Finite.residue_tail, ``Finite.shifted_score, ``Finite.moderate_tail, ``Finite.tilted_tail,
      ``Finite.fixed_rate, ``Finite.dispersion_converse, ``Finite.vanishing_converse] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
  logInfo m!"Checked {count} results from {modules} modules and all entry theorems"
