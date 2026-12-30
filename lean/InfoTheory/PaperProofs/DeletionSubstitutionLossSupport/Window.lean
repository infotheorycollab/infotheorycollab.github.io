import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WholeVariation
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Physical

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {ρ q u : ℝ} {n H L : ℕ}

theorem short_bound (hr : ρ ∈ Interior) (hq : q ∈ Interior)
    (hu : 0 < u) (hu' : u ≤ 1)
    (ht : scale (1-q) ρ ≤ u^4) (hM : 1 ≤ u^4*block (1-q) ρ)
    (hH : u*displacement (1-q) ρ/4 ≤ H)
    (hL : (L:ℝ) ≤ 2*u^5*runLength (1-q) ρ) :
    shortCost ρ H L + 1 + L ≤ 12*u^4*block (1-q) ρ ∧
    (L:ℝ) ≤ 2*u^4*block (1-q) ρ := by
  have hd := sub_pos.mpr hq.2
  have hp := hr.1
  have hs : 0 < scale (1-q) ρ := by unfold scale; positivity
  have hc : 0 < block (1-q) ρ := by unfold block; positivity
  have hi : 0 < displacement (1-q) ρ := by unfold displacement; positivity
  have h1 : runLength (1-q) ρ ≤ block (1-q) ρ := by
    apply (div_le_one hc).mp
    rw [(scales_exact hd hp).2.1]
    exact pow_le_one₀ hs.le (ht.trans (pow_le_one₀ hu.le hu' (n := 4)))
  have h2 : (L:ℝ) ≤ 2*u^4*block (1-q) ρ := hL.trans
    (mul_le_mul (by nlinarith)
      h1 (by unfold runLength; positivity) (by positivity))
  have h3 : 1/ρ^2 ≤ u^4*block (1-q) ρ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ht hc.le)
    unfold block
    exact le_of_eq (by field_simp)
  have h4 : (L:ℝ)/H * (1/ρ^2) ≤ 8*u^4*block (1-q) ρ := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (div_le_div₀ (by unfold runLength; positivity) hL (by positivity) hH) (by positivity))
    rw [displacement_eq hd hp]
    unfold runLength block
    exact le_of_eq (by field_simp; ring)
  unfold shortCost
  rw [add_mul,one_mul]
  exact ⟨by linarith,h2⟩

theorem window_size (hq : q ∈ Interior) (hu : 0 < u) {M w : ℝ}
    (hw : 0 < w) (he : w^2 = (1-q)*M) (hm : 1 ≤ u^4*M)
    (hu' : u^2 ≤ 1/2) (hf : 2*M ≤ (n:ℝ)*q) (hb : 4 ≤ u*w) :
    let p := ⌈u^2*M/q⌉₊
    let H := ⌊u*w/2⌋₊
    0 < p ∧ 0 < H ∧ 2*p ≤ n ∧ u*w/4 ≤ H ∧
      u^2*M ≤ (p:ℝ)*q ∧ (p:ℝ)*q ≤ 2*u^2*M ∧
      2*(2*(H:ℝ))^2 ≤ (p:ℝ)*(2*q*(1-q)) ∧ 8 ≤ (p:ℝ)*(2*q*(1-q)) := by
  let p := ⌈u^2*M/q⌉₊
  let H := ⌊u*w/2⌋₊
  have hq' := hq.1
  have hd := sub_pos.mpr hq.2
  have hM : 0 < M := pos_of_mul_pos_right (he ▸ sq_pos_of_pos hw) hd.le
  have hu1 : u^4 ≤ u^2 := by nlinarith [sq_nonneg (u^2)]
  have h1 : 1 ≤ u^2*M := hm.trans (mul_le_mul_of_nonneg_right hu1 hM.le)
  have hl : u^2*M ≤ (p:ℝ)*q := (div_le_iff₀ hq').mp (Nat.le_ceil _)
  have hr : (p:ℝ)*q ≤ 2*u^2*M := by
    have hh := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ u^2*M/q)) hq'
    rw [add_mul,div_mul_cancel₀ _ hq'.ne'] at hh
    unfold p
    linarith [hq.2]
  have hp : 0 < p := by
    by_contra! h
    rw [show p=0 by omega,Nat.cast_zero,zero_mul] at hl
    linarith
  have hn : 2*p ≤ n := by
    have hs : 2*(p:ℝ) ≤ (n:ℝ) := by
      apply le_of_mul_le_mul_right _ hq'
      linarith [mul_le_mul_of_nonneg_right hu' hM.le]
    exact_mod_cast hs
  have hH : u*w/4 ≤ H := by unfold H; linarith [Nat.lt_floor_add_one (u*w/2)]
  have hHp : 0 < H := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < u*w/4) hH)
  have ht : 2* (u*w)^2 ≤ (p:ℝ)*(2*q*(1-q)) := by
    rw [mul_pow,he]
    linarith [mul_le_mul_of_nonneg_right hl hd.le]
  refine ⟨hp,hHp,hn,hH,hl,hr,?_,?_⟩
  · have hh : 2*(H:ℝ) ≤ u*w := by
      unfold H
      linarith [Nat.floor_le (by positivity : 0 ≤ u*w/2)]
    exact le_trans (by gcongr) ht
  nlinarith

run_cmd do
  for result in #[``short_bound, ``window_size] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
