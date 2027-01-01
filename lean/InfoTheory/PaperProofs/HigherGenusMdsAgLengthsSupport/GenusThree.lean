module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Consequences
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Multiplier

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset Real
open scoped Classical Pointwise ComplexConjugate

variable {ι G : Type*} [Fintype ι] [Group G] [Fintype G]
variable {e : ι → G →* Circle} {r : ℝ} {k m : ℕ}

lemma dense_spectrum (D : GenusThree e r k) (hr : 6 ≤ r) :
    (3/8 - 2350/r)*r^2 ≤ (near e (threshold 3 (Fintype.card ι) k r)).card := by
  have h := price_total D hr D.start (le_refl 0) (by norm_num) _ (Subset.refl _)
  simp [price] at h
  have hp : 0 < r := by linarith
  rw [sub_mul, show 2350/r*r^2=2350*r by field_simp]
  linarith

lemma dense_ratio (D : GenusThree e r k) (hr : 30000 ≤ r) {T : Set G}
    (hT : spectrum e (threshold 3 (Fintype.card ι) k r) ⊆ T) :
    subgroupRatio 3 r T.ncard ≤ 8/3 + 26000/r ∧ 8/3 + 26000/r < 4 := by
  have h := dense_spectrum D (by linarith)
  rw [← near_ncard] at h
  have h1 := h.trans (Nat.cast_le.mpr (Set.ncard_le_ncard hT))
  have hp : 0 < r := by linarith
  have h2 : 1/4 ≤ 3/8-2350/r := by
    linarith [(div_le_iff₀ hp).mpr (show 2350 ≤ 1/8*r by linarith)]
  have h3 : 1/4*r^2 ≤ (T.ncard:ℝ) := (mul_le_mul_of_nonneg_right h2 (sq_nonneg r)).trans h1
  have h4 : 0 < (T.ncard:ℝ) := lt_of_lt_of_le (by positivity) h3
  constructor
  · rw [subgroupRatio, div_le_iff₀ h4, add_mul, div_mul_eq_mul_div]
    norm_num
    rw [sub_mul, div_mul_eq_mul_div] at h1
    have h5 := div_le_div_of_nonneg_right h3 hp.le
    rw [← div_mul_eq_mul_div] at h5
    field_simp at h1 h5 ⊢
    linarith [mul_le_mul_of_nonneg_right h1 hp.le]
  · have : 26000/r ≤ 1 := (div_le_one hp).mpr (by linarith)
    linarith

lemma subgroup_real_nonneg (H : Subgroup G) (a : G →* Circle) :
    0 ≤ (∑ x : H, (a x : ℂ)).re := by
  by_cases h : ∃ x : H, (a x : ℂ) ≠ 1
  · rw [char_cancel (fun x : H => (a x : ℂ)) (fun x y => by simp) h]
    simp
  push Not at h
  simp [h]

/-- Choose a base point by averaging directly over H. Character
orthogonality ensures that adding the remaining points never hurts. -/
lemma subgroup_centre (D : GenusThree e r k) (H : Subgroup G) {R : ℝ}
    (hH : ∀ x ∈ H, deficit e x ≤ R) :
    ∃ p, ((Fintype.card ι:ℝ)-2*R)*Fintype.card H ≤
      ∑ x : H, (charSum (D.eval p 0) x).re := by
  let : Nonempty ι := ⟨D.start⟩
  let t := fun (x : H) => x.val
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have lower (x : H) : n * (n - 2*R) ≤ ‖charSum e (t x)‖^2 := by
    have h' : n - ‖charSum e (t x)‖ ≤ R := hH _ x.2
    nlinarith [sq_nonneg (n - ‖charSum e (t x)‖)]
  have avg : ∑ _ : ι, (n-2*R)*Fintype.card H ≤ ∑ p, ∑ i, (centred e t p i).re := by
    rw [centre_total]
    refine le_trans ?_ (sum_le_sum (fun b _ => lower b))
    simp only [sum_const, card_univ, nsmul_eq_mul, n]
    exact le_of_eq (by ring)
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty avg
  refine ⟨p, hp.trans ?_⟩
  let f (i : Fin (D.size 0)) := (∑ x : H, (D.eval p 0 i x : ℂ)).re
  have h : ∑ i ∈ univ.map D.points, f i ≤ ∑ i, f i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => subgroup_real_nonneg H _)
  rw [sum_map] at h
  simp only [charSum, Complex.re_sum]
  rw [sum_comm]
  simpa only [f, t, D.base, centred, Complex.re_sum] using h

lemma stable_price (D : GenusThree e r k) (hr : 6 ≤ r) (H : Subgroup G) {R : ℝ}
    (hH : ∀ x ∈ H, deficit e x ≤ R)
    (hT : spectrum e (threshold 3 (Fintype.card ι) k r) ⊆ (H : Set G))
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    3/4*r^2 - 4700*r ≤ (Fintype.card H:ℝ) *
      (2*(1+a^2) - a*((Fintype.card ι:ℝ)-2*R)/r) := by
  have hp : 0 < r := by linarith
  obtain ⟨p,hp'⟩ := subgroup_centre D H hH
  let t : H ↪ G := Function.Embedding.subtype (· ∈ H)
  have ht : near e (threshold 3 (Fintype.card ι) k r) ⊆ univ.map t := by
    intro x hx
    exact mem_map.mpr ⟨⟨x,hT (mem_filter.mp hx).2⟩,mem_univ _,rfl⟩
  have h := price_total D hr p ha ha' _ ht
  rw [sum_map] at h
  simp only [price, Complex.div_ofReal_re, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← sum_div] at h
  refine h.trans ?_
  rw [mul_sub]
  apply sub_le_sub le_rfl
  change _ ≤ a * ((∑ x : H, (charSum (D.eval p 0) x).re)/r)
  rw [← mul_div_assoc, ← mul_div_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hp') ha) hp.le



/-- A single multiplier at a = √10/4 suffices. Either the desired bound
already holds, or the strengthened estimate forces P ≤ 1+26000/r. -/
lemma ratio_if_long (D : GenusThree e r k) (hr : 30000 ≤ r) (H : Subgroup G)
    {R : ℝ} (hH : ∀ x ∈ H, deficit e x ≤ R)
    (hT : spectrum e (threshold 3 (Fintype.card ι) k r) ⊆ (H : Set G))
    (hn : √10*r ≤ (Fintype.card ι:ℝ)-2*R) :
    subgroupRatio 3 r (Fintype.card H) ≤ 1 + 26000/r := by
  have hp : 0 < r := by linarith
  have h10 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have h := stable_price D (by linarith) H hH hT
    (a := √10/4) (by positivity) (by nlinarith)
  have ht : 5/2 ≤ √10/4*((Fintype.card ι:ℝ)-2*R)/r := by
    rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg 10), congrArg (fun z => z*r) h10]
  have hu : 3/4*r^2 - 4700*r ≤ (Fintype.card H:ℝ)*(3/4) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hv := (dense_ratio D hr hT).1.trans (dense_ratio D hr hT).2.le
  rw [← Set.fintypeCard_eq_ncard, subgroupRatio, div_le_iff₀ (by positivity)] at hv
  change r^2 ≤ 4*(Fintype.card H:ℝ) at hv
  rw [subgroupRatio, div_le_iff₀ (by positivity)]
  norm_num
  field_simp
  linarith [mul_le_mul_of_nonneg_right hu hp.le]

lemma mix_three_limit {x P : ℝ} (hr : 30000 ≤ r) (hp : 0 ≤ P)
    (hp' : P ≤ 1+26000/r) (h : Mix 3 P (x/(r+scale 3 (3-1)*P))) :
    x ≤ √10*r + 27000 := by
  have hr' : 0 < r := by linarith
  have he := h.three hp
  have h10 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have ha : 3 ≤ √10 := by nlinarith [Real.sqrt_nonneg 10]
  have hb : P ≤ 2 := by linarith [(div_le_one hr').mpr (show 26000 ≤ r by linarith)]
  have hc : 2*√(P/2+2) ≤ √10 + 26000/r := by
    have hd := Real.sq_sqrt (show 0 ≤ P/2+2 by positivity)
    have hd' : 0 ≤ 26000/r := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ha hd', sq_nonneg (2*√(P/2+2)-√10)]
  have hd : 2*√(P/2+2) ≤ 4 := by nlinarith [Real.sq_sqrt (show 0 ≤ P/2+2 by positivity)]
  norm_num [scale] at he
  rw [div_le_iff₀ (by positivity)] at he
  have hh := mul_le_mul_of_nonneg_right hc hr'.le
  rw [add_mul, div_mul_cancel₀ _ hr'.ne'] at hh
  linarith [mul_le_mul_of_nonneg_right hd hp]

lemma stable_genus_three (D : GenusThree e r k) (hr : 30000 ≤ r)
    (hm : RadiusFacts 3 (Fintype.card ι) k r m)
    (he : let B := spectrum e (threshold 3 (Fintype.card ι) k r)
          B ^ m = (Subgroup.closure B : Set G)) :
    (Fintype.card ι:ℝ) ≤ √10*r + (√10+2*27000)*rootConstant 3 *
      (rootError (Fintype.card ι) k r * r) := by
  let L := threshold 3 (Fintype.card ι) k r
  let B := spectrum e L
  let H := Subgroup.closure B
  let R := (m:ℝ)^2*L
  have hr' : 0 < r := by linarith
  have hl : 0 ≤ L := threshold_nonneg (by linarith) _ _ _
  have hR : 0 ≤ R := by unfold R; positivity
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm.positive
  have hmr := (one_le_div hm').mpr hm.upper
  apply hm.transfer le_rfl (Real.sqrt_nonneg 10) (by norm_num)
  change (Fintype.card ι:ℝ)-4*R ≤ _
  by_cases hn : (Fintype.card ι:ℝ)-2*R < √10*r
  · linarith
  let : Nonempty ι := ⟨D.start⟩
  have hH (x : G) (hx : x ∈ H) : deficit e x ≤ R :=
    deficit_pow e hl m (by rw [show B^m = (H : Set G) from he]; exact hx)
  have hp := ratio_if_long D hr H hH Subgroup.subset_closure (not_lt.mp hn)
  have h := mixed_bound D.toTraceData (by linarith) (by decide : 3 ≤ 3)
    (Function.Embedding.subtype (· ∈ H)) (R := R) (fun b => hH _ b.2)
  refine (mix_three_limit hr (by unfold subgroupRatio; positivity) hp h).trans ?_
  linarith



def threeCost := max ((nextLead 3+2*shellCost 3)*rootConstant 3)
  ((√10+2*27000)*rootConstant 3)

lemma threeCost_pos : 0 < threeCost := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  unfold rootConstant
  positivity

lemma next_three : nextLead 3 ≤ √10 := by
  have h : nextLead 3 = 2*√2 := by
    norm_num [nextLead, Real.cos_pi_div_four]
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  rw [h]
  nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num),
    Real.sq_sqrt (show 0 ≤ (10:ℝ) by norm_num), Real.sqrt_nonneg 10]

/-- Corollary 1, equation (26). -/
theorem genus_three (D : GenusThree e r k) (hr : 30000 ≤ r) (hl : 1 ≤ log (r^2))
    (hh : 64*log (r^2) ≤ (min k (Fintype.card ι-k):ℕ)) :
    (Fintype.card ι:ℝ) ≤ √10*r + threeCost*(rootError (Fintype.card ι) k r * r) := by
  have hr' : 0 < r := by linarith
  have hN : (Fintype.card ι:ℝ) ≤ 3*r^2 := by
    have he := Fintype.card_le_of_injective _ D.points.injective
    rw [Fintype.card_fin] at he
    exact (Nat.cast_le.mpr he).trans (D.size_upper (by linarith))
  have hm := floor_radius (g := 3) (k := k) (by linarith : 1 ≤ r) hl hN (by rw [show 8*((3:ℕ)+5:ℝ)=64 by norm_num]; exact hh)
  have hL : 0 ≤ log (r^2) := by linarith
  have hc : 0 ≤ rootError (Fintype.card ι) k r * r := by unfold rootError; positivity
  let B := spectrum e (threshold 3 (Fintype.card ι) k r)
  by_cases he : B ^ radius 3 (Fintype.card ι) k r = (Subgroup.closure B : Set G)
  · exact (stable_genus_three D hr hm he).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hc))
  have hlarge : Large 3 r := by
    constructor <;> norm_num [loss, tailFactor, weilFactor] <;> linarith
  exact (growth_shell D.toCodeData (by decide) hlarge hm he).trans
    (add_le_add (mul_le_mul_of_nonneg_right next_three hr'.le)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hc))

lemma log_to_fixed (hr : 1 ≤ r) : log (r^2) ≤ fixedError r := by
  have hL := log_nonneg (one_le_pow₀ hr (n := 2))
  have hp : 0 < r := by linarith
  have hu : log (r^2) ≤ r := by
    have h := log_le_sub_one_of_pos (show 0 < r/2 by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at h
    rw [Real.log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold fixedError
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [cubeRoot _ (by positivity), pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL hu 2) hL

def threeRate (ρ : ℝ) := max (128/min ρ (1-ρ)) (threeCost*rateRoot ρ)

/-- Fixed-rate form including the complementary small-h regime. -/
theorem genus_three_rate (D : GenusThree e r k) (hr : 30000 ≤ r) (hl : 1 ≤ log (r^2))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hrate : k = ⌊ρ*Fintype.card ι⌋₊) :
    (Fintype.card ι:ℝ) ≤ √10*r + threeRate ρ * fixedError r := by
  have hL : 0 ≤ log (r^2) := by linarith
  have hE : 0 ≤ fixedError r := by unfold fixedError; positivity
  have hμ := lt_min hρ (sub_pos.mpr hρ')
  by_cases hh : 64*log (r^2) ≤ (min k (Fintype.card ι-k):ℕ)
  · refine (fixed_transfer hρ hρ' D.dimension D.codimension hrate (by linarith : 1 ≤ r)
      (by nlinarith [Real.sqrt_nonneg 10, Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)] : 1 ≤ √10)
      threeCost_pos.le (genus_three D hr hl hh)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
  have h := min_dimension hρ hρ' D.dimension D.codimension hrate
  have hn : (Fintype.card ι:ℝ) ≤ 128/min ρ (1-ρ) * log (r^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  have hr' : 0 < r := by linarith
  exact hn.trans ((mul_le_mul (le_max_left _ _) (log_to_fixed (by linarith)) hL
    (le_trans (by positivity) (le_max_left _ _))).trans (le_add_of_nonneg_left (by positivity)))

open Filter Topology

theorem fixed_error_limit :
    Tendsto (fun r => fixedError r / r) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have he : Tendsto (fun x : ℝ => (2*(log x / x))^(1/3:ℝ)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using
      ((tendsto_const_nhds (x := (2:ℝ))).mul hlog).rpow_const
        (p := (1/3:ℝ)) (Or.inr (by norm_num))
  apply he.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have h1 := log_nonneg hx.le
  have hp : 0 < x := by linarith
  have hs : 0 ≤ log (x^2) := log_nonneg (one_le_pow₀ hx.le)
  unfold fixedError
  apply le_antisymm <;> apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) <;>
    rw [div_pow, cubeRoot _ (by positivity), cubeRoot _ (by positivity), log_pow] <;>
    push_cast <;> field_simp <;> exact le_rfl

theorem genus_three_limsup {α : Type*} {l : Filter α} [l.NeBot] {a : α → ℝ} {N : α → ℕ}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (ha : Tendsto a l atTop)
    (hA : ∀ᶠ i in l, N i = 0 ∨ ∃ (X : Type) (_ : Group X) (_ : Fintype X) (f : Fin (N i) → X →* Circle),
      Nonempty (GenusThree f (a i) ⌊ρ*N i⌋₊)) :
    limsup (fun i => (N i:ℝ) / a i) l ≤ √10 ∧ √10 < 3.1623 := by
  refine ⟨?_, by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]⟩
  let v (i : α) := √10 + threeRate ρ*(fixedError (a i)/a i)
  have hv : Tendsto v l (𝓝 (√10)) := by
    simpa only [mul_zero, add_zero, Function.comp_def, v] using
      (tendsto_const_nhds (x := √10)).add
        ((tendsto_const_nhds (x := threeRate ρ)).mul (fixed_error_limit.comp ha))
  have hu : ∀ᶠ i in l, (N i:ℝ) / a i ≤ v i := by
    filter_upwards [hA, ha.eventually (eventually_ge_atTop 30000),
      (Real.tendsto_log_atTop.comp ha).eventually (eventually_ge_atTop 1)]
      with i hi hi1 hi2
    have hpos : 0 < a i := by linarith
    have hl : 1 ≤ log (a i ^ 2) := by
      rw [log_pow]
      change 1 ≤ log (a i) at hi2
      norm_num
      linarith
    rcases hi with h0 | ⟨X,_,_,f,⟨D⟩⟩
    · rw [h0, Nat.cast_zero, zero_div]
      have hμ := lt_min hρ (sub_pos.mpr hρ')
      have h3 : 0 ≤ threeRate ρ := le_trans (by positivity) (le_max_left _ _)
      have hE : 0 ≤ fixedError (a i) := by unfold fixedError; have : 0 ≤ log (a i ^ 2) := (by linarith); positivity
      unfold v
      positivity
    have h := genus_three_rate D hi1 hl hρ hρ' (by rw [Fintype.card_fin])
    rw [Fintype.card_fin] at h
    refine (div_le_div_of_nonneg_right h hpos.le).trans_eq ?_
    unfold v
    field_simp
  have hl : ∀ᶠ i in l, 0 ≤ (N i:ℝ) / a i := by
    filter_upwards [ha.eventually (eventually_gt_atTop 0)] with i hi using by positivity
  exact (limsup_le_limsup hu (isCoboundedUnder_le_of_eventually_le _ hl)
    hv.isBoundedUnder_le).trans_eq hv.limsup_eq

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
