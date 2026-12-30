import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankGeometry
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
variable {n k N D L R b i r : ℕ} {q t w β γ κ : ℝ}
noncomputable section

def clippedMean (hq : q ∈ Interior) (x : Word n) (z : Word k) (D N y : ℕ) :=
  if y < N then localMean hq x z D y else 0

theorem clipped_nonneg (hq : q ∈ Interior) (x : Word n) (z : Word k) (D N y : ℕ) :
    0 ≤ clippedMean hq x z D N y := by
  unfold clippedMean
  split
  · exact localMean_nonneg _ _ _ _ _
  exact le_rfl

theorem clipped_shift (hq : q ∈ Interior) (x v : Word n) (D N L : ℕ) (hN : (N:ℝ) ≤ n*q) :
    ∑ j ∈ Finset.range N, clippedMean hq x (extract v x) D N (j+L) ≤ lossRank hq x v D := by
  let f := clippedMean hq x (extract v x) D N
  have h₁ : ∑ j ∈ Finset.range (L+N), f j = ∑ j ∈ Finset.range N, f j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.le_add_left _ _))
    intro i _ hi
    exact if_neg (mt Finset.mem_range.mpr hi)
  have h₂ : (∑ j ∈ Finset.range N, f j) ≤ lossRank hq x v D := by
    refine le_trans (le_of_eq ?_) (localMean_total hq x v D hN)
    exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
  rw [Finset.sum_range_add] at h₁
  rw [← h₁] at h₂
  simp_rw [Nat.add_comm _ L]
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => clipped_nonneg _ _ _ _ _ _)).trans h₂

def penalty (n D : ℕ) (q β γ : ℝ) :=
  β+2*γ+4*((n:ℝ)*q*(1-q)+1)/D

theorem lagFee_mean (hq : q ∈ Interior) (x : Word n) (z : Word k) (hw : 0 < w)
    (hD : 0 < D) (hi : i < b) (hr : r < R)
    (hR : (b:ℝ)*R ≤ n*q) (hF : (n:ℝ)*q ≤ b*(R+1:ℝ))
    (ht : t ∈ Set.Icc 0 1) (hp : |t*n*q-i*R| ≤ b)
    (hb : 0 < β) (hg : 0 < γ) (hk : 0 < κ)
    (hv : ((R:ℝ)+b+2)*(1-q) ≤ β^2)
    (hu : ((L:ℝ)+2)*(1-q) ≤ γ^2)
    (hn : (n:ℝ)*q*(1-q) ≤ κ^2) :
    (∑ u, (masks hq n).pmf u * lagFee q t w x u z R L i r) ≤
    clippedMean hq x z D (b*R) (i*R+r) + clippedMean hq x z D (b*R) (i*R+r+L) +
    penalty n D q β γ + (if r < R-L then 0 else 2*κ) := by
  have ht' : ⌊t*n⌋₊ ≤ n := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg n) ht.2)
  by_cases hl : r+L < R
  · let y := i*R+r
    have hy : y+L < b*R := by
      have := Nat.mul_le_mul_right R (show i+1 ≤ b from hi)
      rw [Nat.add_mul,one_mul] at this
      unfold y
      omega
    have h₁ : y < b*R := by omega
    have h₂ : ((y+L:ℕ):ℝ) ≤ n*q := (Nat.cast_le.mpr hy.le).trans (by rwa [Nat.cast_mul])
    have h₃ : (y:ℝ) ≤ n*q := (Nat.cast_le.mpr (Nat.le_add_right _ L)).trans h₂
    have hj : ⌊(y:ℝ)/q⌋₊ ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hq.1).mpr h₃)
    have hk' : ⌊((y+L:ℕ):ℝ)/q⌋₊ ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hq.1).mpr h₂)
    have he := amount_mean hq x z y hj hk' hD ht'
      (floor_rank_error hq (by positivity)) (floor_rank_error hq (by positivity)) hb hg
      ((cell_position hq ht hp hr).trans hv)
      ((two_floor_variance hq (by positivity) (by positivity)
        (by rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg L)])).trans hu)
    unfold y at hy h₁
    rw [Nat.cast_add y L] at he
    simp only [lagFee,if_pos hl,if_pos (show r < R-L by omega),add_zero,clippedMean,
      if_pos hy,if_pos h₁,penalty]
    exact he
  have hp' : 0 ≤ penalty n D q β γ := by
    have := hq.1
    have := sub_pos.mpr hq.2
    unfold penalty
    positivity
  simp only [lagFee,if_neg hl,if_neg (show ¬r < R-L by omega)]
  exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg (clipped_nonneg _ _ _ _ _ _)
    (clipped_nonneg _ _ _ _ _ _)) hp') (rounded_mean hq hw ht' hk hn)

end

run_cmd do
  for result in #[``clipped_nonneg, ``clipped_shift, ``lagFee_mean] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
