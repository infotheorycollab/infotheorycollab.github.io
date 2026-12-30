import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TriangleClip
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagSignal
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}
open InfoTheory.Bridge
variable {k : ℕ}

def blockSeq (k r : ℕ) (x : Word (m+1)) (i : Fin (m+1)) :=
  x ⟨((i.val+r)/k)%(m+1),Nat.mod_lt _ (by omega)⟩

noncomputable def trialLaw (m : ℕ) (hk : 0 < k) : ProbDist (Word (m+1)) where
  pmf y := (∑ r ∈ Finset.range k,
    (ProbDist.uniform.map (blockSeq (m := m) k r)).pmf y)/k
  nonneg y := div_nonneg (Finset.sum_nonneg fun _ _ => ProbDist.nonneg _ _) (by positivity)
  sum_one := by
    rw [← Finset.sum_div,Finset.sum_comm]
    simp [ProbDist.sum_one,hk.ne']

theorem trial_expect (hk : 0 < k) (g : Word (m+1) → ℝ) :
    (∑ y, (trialLaw m hk).pmf y * g y) =
      (∑ r ∈ Finset.range k, ∑ x, ProbDist.uniform.pmf x * g (blockSeq k r x))/k := by
  simp only [trialLaw,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun r _ => (sum_pmf_mul_comp _ _ _).symm

theorem phase_end (hk : 0 < k) (g : Word m → ℝ) :
    (∑ x, ProbDist.uniform.pmf x * g (fun i => blockSeq k k x i.castSucc)) =
    (∑ x, ProbDist.uniform.pmf x * g (fun i => blockSeq k 0 x i.castSucc)) := by
  let p : Equiv.Perm (Word (m+1)) :=
    Equiv.arrowCongr (Equiv.addRight (1 : Fin (m+1))).symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp p (fun x => ProbDist.uniform.pmf x * g (fun i => blockSeq k 0 x i.castSucc))]
  apply Finset.sum_congr rfl
  intro x _
  have he : (fun i : Fin m => blockSeq k k x i.castSucc) =
      (fun i : Fin m => blockSeq k 0 (p x) i.castSucc) := by
    funext i
    change x ⟨((i.val+k)/k)%(m+1),Nat.mod_lt _ (by omega)⟩ = x (⟨((i.val+0)/k)%(m+1),Nat.mod_lt _ (by omega)⟩ + 1)
    congr 1
    apply Fin.ext
    have hm : 1 < m+1 := by have := i.isLt; omega
    simp only [Fin.val_add,Nat.add_zero,Nat.add_div_right _ hk,Fin.val_one',
      Nat.mod_add_mod,Nat.add_mod_mod]
  rw [he]
  rfl

theorem trial_stationary (m : ℕ) (hk : 0 < k) : stationary (trialLaw m hk).pmf := by
  intro g
  rw [trial_expect,trial_expect]
  let f r := ∑ x, ProbDist.uniform.pmf x * g (fun i => blockSeq k r x i.castSucc)
  have he : f k = f 0 := phase_end hk g
  have hv (r) (x : Word (m+1)) : (fun i : Fin m => blockSeq k r x i.succ) =
      (fun i : Fin m => blockSeq k (r+1) x i.castSucc) := by
    funext i
    simp only [blockSeq,Fin.val_succ,Fin.val_castSucc,show i.val+1+r=i.val+(r+1) by omega]
  simp_rw [hv]
  change (∑ r ∈ Finset.range k, f r)/k = (∑ r ∈ Finset.range k, f (r+1))/k
  congr 1
  linarith only [Finset.sum_range_succ f k,Finset.sum_range_succ' f k,he]

noncomputable def trialCell (m : ℕ) (hk : 0 < k) : Cell m :=
  ⟨(trialLaw m hk).pmf,by
    refine ⟨⟨(trialLaw m hk).nonneg,?_⟩,(trialLaw m hk).sum_one,trial_stationary m hk⟩
    intro y
    exact (Finset.single_le_sum (s := Finset.univ)
      (fun z _ => (trialLaw m hk).nonneg z) (Finset.mem_univ y)).trans_eq (trialLaw m hk).sum_one⟩

run_cmd do
  for result in #[``trial_expect, ``phase_end, ``trial_stationary] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}
variable {k : ℕ}

theorem fair_pair (i j : Fin (m+1)) :
    (∑ x : Word (m+1), ProbDist.uniform.pmf x * (sign (x i)*sign (x j))) =
      if i = j then (1:ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    have he (a) : sign a * sign a = 1 := by cases a <;> simp [sign]
    simp only [he,mul_one,ProbDist.sum_one,if_true]
  rw [if_neg h]
  let f := fun x : Word (m+1) => ProbDist.uniform.pmf x * (sign (x i)*sign (x j))
  have hs (x) : f (Quadratic.flip i x) = -(f x) := by
    have he (a) : sign (!a) = -(sign a) := by cases a <;> simp [sign]
    simp [f,ProbDist.uniform,Quadratic.flip,he,Ne.symm h]
  have ht := Equiv.sum_comp (Quadratic.flip i) f
  simp only [hs,Finset.sum_neg_distrib] at ht
  change (∑ x, f x) = 0
  linarith

theorem phase_pair (hk : 0 < k) (j : Fin (m+1)) {r : ℕ} (hr : r < k) :
    (∑ x, ProbDist.uniform.pmf x * (sign (blockSeq k r x 0)*sign (blockSeq k r x j))) =
      if r < k-j.val then (1:ℝ) else 0 := by
  unfold blockSeq
  rw [fair_pair]
  have hp : (j.val+r)/k ≤ j.val :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr (by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_of_le_of_lt (Nat.le_mul_of_pos_right _ hk) hr))
  have h : (j.val+r)/k < m+1 := hp.trans_lt j.isLt
  simp only [Fin.ext_iff,Fin.val_zero,zero_add,Nat.div_eq_of_lt hr,Nat.zero_mod,
    Nat.mod_eq_of_lt h]
  by_cases e : r < k-j.val
  · rw [Nat.div_eq_of_lt (show j.val+r < k by omega),if_pos rfl,if_pos e]
  have hn : 0 ≠ (j.val+r)/k := by
    intro ha
    have := (Nat.div_lt_iff_lt_mul hk).mp (show (j.val+r)/k < 1 by omega)
    rw [one_mul] at this
    omega
  rw [if_neg hn,if_neg e]

theorem trial_correlation (hk : 0 < k) (j : Fin (m+1)) :
    pair (trialCell m hk) 0 j = ((k-j.val:ℕ):ℝ)/k := by
  change (∑ x, (trialLaw m hk).pmf x * (sign (x 0)*sign (x j))) = _
  rw [trial_expect hk (fun x => sign (x 0)*sign (x j))]
  congr 1
  have he : (Finset.range k).filter (fun r => r < k-j.val) = Finset.range (k-j.val) := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  refine Eq.trans (Finset.sum_congr rfl fun r hr => phase_pair hk j (Finset.mem_range.mp hr)) ?_
  rw [← Finset.sum_filter,he]
  simp

theorem trial_intensity (hk : 0 < k) (hm : 1 ≤ m) {s : ℝ} (hl : (k:ℝ)*s = 2) :
    intensity s (trialCell m hk) = 1/4 := by
  rw [intensity,trial_correlation]
  simp only [min_eq_left hm,Nat.cast_sub hk,Nat.cast_one]
  have hs : s ≠ 0 := by intro h; simp [h] at hl
  field_simp
  linarith

run_cmd do
  for result in #[``fair_pair, ``phase_pair, ``trial_correlation, ``trial_intensity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}
variable {k : ℕ} {s δ : ℝ}

theorem trial_knot (hk : 0 < k) (j : Fin (m+2)) :
    knot (trialCell m hk) j ∈ Set.Icc (0:ℝ) (((k-j.val:ℕ):ℝ)/k) := by
  by_cases h : j.val < m+1
  · let i : Fin (m+1) := ⟨j.val,h⟩
    have he : j = i.castSucc := Fin.ext rfl
    rw [he,knot_left,trial_correlation]
    have hl : (i.val:ℝ) ≤ m+1 := by exact_mod_cast i.isLt.le
    have ht := (div_le_one (by positivity : 0 < (m:ℝ)+1)).mpr hl
    exact ⟨mul_nonneg (sub_nonneg.mpr ht) (by positivity),
      mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))⟩
  rw [show j = Fin.last (m+1) by ext; simp; omega,knot_end]
  exact ⟨le_rfl,by positivity⟩

noncomputable def ramp (k j : ℕ) : ℝ := ((k-j:ℕ):ℝ)^3/(3*k^2)

theorem trial_interval (hk : 0 < k) (j : Fin (m+1)) :
    (∫ t in (0:ℝ)..1, interpolate (trialCell m hk) j t ^ 2) ≤
      ramp k j.val - ramp k (j.val+1) := by
  obtain ⟨hl,hl'⟩ := trial_knot hk j.castSucc
  obtain ⟨hr,hr'⟩ := trial_knot hk j.succ
  simp only [Fin.val_castSucc,Fin.val_succ] at hl' hr'
  unfold interpolate
  rw [linear_integral]
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (pow_le_pow_left₀ hl hl' 2)
      (mul_le_mul hl' hr' hr (by positivity))) (pow_le_pow_left₀ hr hr' 2))
        (by norm_num : (0:ℝ) ≤ 3)) ?_
  unfold ramp
  by_cases hj : j.val < k
  · rw [Nat.cast_sub hj.le,Nat.cast_sub (show j.val+1 ≤ k by omega),Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)
  simp [Nat.sub_eq_zero_of_le (show k ≤ j.val by omega),
    Nat.sub_eq_zero_of_le (show k ≤ j.val+1 by omega)]

noncomputable def trial (b m : ℕ) (hk : 0 < k) : Space b m := fun _ => trialCell m hk

theorem trial_energy (hδ : 0 ≤ δ) (hs : 0 < s) (hk : 0 < k) (hl : (k:ℝ)*s = 2) :
    ‖signal δ s (trial b m hk)‖^2 ≤ b*δ*(2/3) := by
  rw [signal_sq hδ hs.le]
  have h : (∑ j : Fin (m+1), (∫ t in (0:ℝ)..1,
      interpolate (trialCell m hk) j t ^ 2)) ≤ (k:ℝ)/3 := by
    refine le_trans (Finset.sum_le_sum fun j _ => trial_interval hk j) ?_
    rw [Fin.sum_univ_eq_sum_range (fun j => ramp k j-ramp k (j+1)),Finset.sum_range_sub']
    exact (sub_le_self _ (by unfold ramp; positivity)).trans_eq
      (by unfold ramp; rw [Nat.sub_zero]; field_simp)
  simp only [trial,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b)) (mul_nonneg hδ hs.le)) ?_
  exact le_of_eq (by linarith [congrArg (fun r : ℝ => b*δ*r) hl])

run_cmd do
  for result in #[``trial_knot, ``trial_interval, ``trial_energy] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
