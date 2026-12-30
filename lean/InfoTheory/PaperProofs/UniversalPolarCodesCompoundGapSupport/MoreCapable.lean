import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.UniversalConverse
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.ToeplitzKernel
import InfoTheory.Bridge.MrsGerber
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ReliabilityGarbling

/-!
# Lemma 6(1): the BSC is the worst case for the profile defect

Mrs. Gerber's lemma (convexity of `u ↦ h(h⁻¹(u) ⋆ α)`, proved in the library)
gives the single-letter ordering: among channels of the same entropy, the BSC
is the least capable. The derivative formula for the code entropy along a path
of label laws tensorizes it. The prefix identity then turns it into an
inequality between the prefix entropies of any kernel, and hence between the
profile defects `D_G`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Toeplitz

open InfoTheory.Solutions.PolarCodeScalingExponent InfoTheory.Bridge NoiseEntropy
open InfoTheory.Problems.PolarCodeScalingExponent
open CodeModel Interp BinaryF PrefixIdentity UniversalConverse

variable {ℓ : ℕ} {K : Type} [Fintype K]

/-- The BSC with crossover `q ≤ 1/2`, as a one-label channel. -/
noncomputable def Rb (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) : ReliabilityLabels Unit where
  law := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  crossover _ := q
  crossover_nonneg _ := h0
  crossover_le_half _ := h1

theorem Rb_entropy (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) :
    (Rb q h0 h1).channel.entropy = binaryEntropy q := by
  rw [ReliabilityLabels.entropy_channel]; simp [Rb]

/-- `W` on the enlarged label set `Option K`. -/
noncomputable def extW (R : ReliabilityLabels K) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) :
    ReliabilityLabels (Option K) where
  law := ⟨fun o => o.elim 0 R.law.pmf, fun o => by cases o <;> simp [R.law.nonneg],
    by rw [Fintype.sum_option]; simp [R.law.sum_one]⟩
  crossover o := o.elim q R.crossover
  crossover_nonneg o := by cases o <;> simp [h0, R.crossover_nonneg]
  crossover_le_half o := by
    cases o with
    | none => exact h1
    | some l => exact R.crossover_le_half l

/-- The BSC on the enlarged label set. -/
noncomputable def extB (R : ReliabilityLabels K) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) :
    ReliabilityLabels (Option K) where
  law := ⟨fun o => o.elim 1 fun _ => 0, fun o => by cases o <;> simp,
    by rw [Fintype.sum_option]; simp⟩
  crossover := (extW R q h0 h1).crossover
  crossover_nonneg := (extW R q h0 h1).crossover_nonneg
  crossover_le_half := (extW R q h0 h1).crossover_le_half

variable (R : ReliabilityLabels K) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2)

theorem extW_equiv : ChEquiv R.channel (extW R q h0 h1).channel := by
  classical
  have hne : Nonempty K := by
    by_contra h
    have := R.law.sum_one
    rw [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨a₀⟩ := hne
  constructor
  · refine ReliabilityLabels.degradesTo_of_label_kernel R _
      ⟨fun l o => if o = some l then 1 else 0, fun l o => by positivity, fun l => by simp⟩ ?_ ?_
    · intro o
      cases o with
      | none => simp [extW]
      | some l => simp [extW, eq_comm]
    · intro l o h
      by_cases ho : o = some l
      · subst ho; exact le_rfl
      · simp [ho] at h
  · refine ReliabilityLabels.degradesTo_of_label_kernel _ R
      ⟨fun o l => if l = o.getD a₀ then 1 else 0, fun l o => by positivity, fun l => by simp⟩ ?_ ?_
    · intro l
      rw [Fintype.sum_option]
      simp [extW]
    · intro o l h
      cases o with
      | none => simp [extW] at h
      | some l' =>
        by_cases ho : l = l'
        · subst ho; exact le_rfl
        · simp [ho] at h

theorem extB_equiv : ChEquiv (Rb q h0 h1).channel (extB R q h0 h1).channel := by
  classical
  constructor
  · refine ReliabilityLabels.degradesTo_of_label_kernel _ _
      ⟨fun _ o => if o = none then 1 else 0, fun l o => by positivity, fun l => by simp⟩ ?_ ?_
    · intro o; cases o <;> simp [extB, Rb]
    · intro l o h
      cases o with
      | none => exact le_rfl
      | some l => simp at h
  · refine ReliabilityLabels.degradesTo_of_label_kernel _ _
      ⟨fun _ _ => 1, fun l o => zero_le_one, fun l => by simp⟩ ?_ ?_
    · intro o; rw [Fintype.sum_option]; simp [extB, Rb]
    · intro o l h
      cases o with
      | none => exact le_rfl
      | some l => simp [extB] at h

theorem fb_eq_entropy {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    fb (1 - 2 * q) = Real.log 2 * (1 - binaryEntropy q) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have := fbits_eq (z := 1 - 2 * q) (by linarith) (by linarith)
  rw [fbits, show (1 - (1 - 2 * q)) / 2 = q by ring] at this
  rw [this]; field_simp

/-- Mrs. Gerber form of the single-use information. -/
theorem iota_eq {q α : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (ha0 : 0 ≤ α) (ha1 : α ≤ 1) :
    iota (1 - 2 * q) (1 - 2 * α) =
      Real.log 2 * (mglFun α (binaryEntropy q) - binaryEntropy q) := by
  have hc : (1 - 2 * q) * (1 - 2 * α) = 1 - 2 * binaryConv q α := by unfold binaryConv; ring
  have hc0 : 0 ≤ binaryConv q α := by
    unfold binaryConv
    nlinarith [mul_nonneg h0 (sub_nonneg.2 ha1), mul_nonneg (sub_nonneg.2 h1) ha0]
  have hc1 : binaryConv q α ≤ 1 := by
    unfold binaryConv
    nlinarith [mul_nonneg h0 ha0, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha1)]
  rw [iota, hc, fb_eq_entropy h0 h1, fb_eq_entropy hc0 hc1, mglFun_binaryEntropy α h0 h1]
  ring

theorem iota_neg (ρ m : ℝ) : iota ρ (-m) = iota ρ m := by
  unfold iota; rw [mul_neg, fb_neg]

/-- **The BSC is least capable**, single-letter form. -/
theorem gain_nonneg (hent : R.channel.entropy = binaryEntropy q) {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ gainFn (fun a => (extW R q h0 h1).law.pmf a - (extB R q h0 h1).law.pmf a)
      (relOf (extW R q h0 h1)) m := by
  wlog hm0 : 0 ≤ m generalizing m
  · have := this (m := -m) (by rwa [abs_neg]) (by linarith)
    unfold gainFn at this ⊢
    simpa only [iota_neg] using this
  have hm1 := (abs_le.1 hm).2
  obtain ⟨α, hα⟩ : ∃ α, m = 1 - 2 * α := ⟨(1 - m) / 2, by ring⟩
  have ha0 : 0 ≤ α := by linarith
  have ha1 : α ≤ 1 / 2 := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hEnt := ReliabilityLabels.entropy_channel R
  rw [hent] at hEnt
  have hmem : ∀ l, binaryEntropy (R.crossover l) ∈ Set.Icc (0 : ℝ) 1 := fun l => by
    have h2 := R.crossover_nonneg l
    have h3 := R.crossover_le_half l
    rw [Known.binaryEntropy_eq_binEntropy h2 (by linarith)]
    exact ⟨div_nonneg (Real.binEntropy_nonneg h2 (by linarith)) hl.le,
      (div_le_one hl).2 Real.binEntropy_le_log_two⟩
  have hJ := (convexOn_mglFun ha0 ha1).map_sum_le (t := Finset.univ) (w := R.law.pmf)
    (p := fun l => binaryEntropy (R.crossover l)) (fun l _ => R.law.nonneg l) R.law.sum_one
    (fun l _ => hmem l)
  simp only [smul_eq_mul] at hJ
  rw [← hEnt] at hJ
  have hgain : gainFn (fun a => (extW R q h0 h1).law.pmf a - (extB R q h0 h1).law.pmf a)
      (relOf (extW R q h0 h1)) m = Real.log 2 *
        ((∑ l, R.law.pmf l * mglFun α (binaryEntropy (R.crossover l))) -
          mglFun α (binaryEntropy q)) := by
    unfold gainFn
    rw [Fintype.sum_option]
    simp only [relOf, extW, extB, Option.elim]
    rw [hα, iota_eq h0 (by linarith) ha0 (by linarith)]
    have : ∀ l, (R.law.pmf l - 0) * iota (1 - 2 * R.crossover l) (1 - 2 * α) =
        Real.log 2 * (R.law.pmf l * mglFun α (binaryEntropy (R.crossover l))) -
          Real.log 2 * (R.law.pmf l * binaryEntropy (R.crossover l)) := fun l => by
      rw [iota_eq (R.crossover_nonneg l) (by linarith [R.crossover_le_half l]) ha0 (by linarith)]
      ring
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hEnt]
    ring
  rw [hgain]
  exact mul_nonneg hl.le (by linarith)

/-- **Tensorized ordering.** For every kernel, the BSC minimizes every prefix
entropy among channels of the same entropy. -/
theorem prefix_entropy_ge (hent : R.channel.entropy = binaryEntropy q)
    {G M : Fin ℓ → Fin ℓ → ZMod 2} (hM : Function.LeftInverse (kernelWord M) (kernelWord G))
    {k : ℕ} (hk : k ≤ ℓ) :
    (Rb q h0 h1).labelPrefixEntropy M hk ≤ R.labelPrefixEntropy M hk := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hanti := condEnt_antitoneOn (lawOf_ok (extB R q h0 h1)) (lawOf_ok (extW R q h0 h1))
    (relOf_ok (extW R q h0 h1)) (prefixCode M k) (fun m hm => gain_nonneg R q h0 h1 hent hm)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [mix_zero, mix_one] at hanti
  have e1 := condEnt_prefixCode (extW R q h0 h1) hM hk
  have e2 := condEnt_prefixCode (extB R q h0 h1) hM hk
  have hrel : relOf (extB R q h0 h1) = relOf (extW R q h0 h1) := rfl
  rw [hrel] at e2
  rw [e1, e2] at hanti
  have h3 := le_of_mul_le_mul_right hanti hl
  have hEW := extW_equiv R q h0 h1
  have hEB := extB_equiv R q h0 h1
  rw [← hEW.entropy_eq, ← hEB.entropy_eq, hent, Rb_entropy] at h3
  rw [ReliabilityLabels.labelPrefixEntropy_eq_child_sum _ G M hM hk,
    ReliabilityLabels.labelPrefixEntropy_eq_child_sum _ G M hM hk]
  simp only [(hEW.child G _).entropy_eq, (hEB.child G _).entropy_eq]
  linarith

variable {b T L : ℕ} {B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)}

/-- **Lemma 6(1).** `D_G(W) ≤ D_G(BSC)` at equal entropy, for every realization
with `B 0` invertible. -/
theorem DG_le_bsc (hent : R.channel.entropy = binaryEntropy q) (hL : 2 ≤ L) (hB : IsUnit (B 0))
    {r : ℕ} (hr : r < b) : DG L B T R r ≤ DG L B T (Rb q h0 h1) r := by
  obtain ⟨G, -, hG⟩ := exists_kernel (T := T) hL hB
  have hle1 : T * r + 0 ≤ b * T + L := by
    have := Nat.mul_le_mul_left T hr.le
    rw [mul_comm T b] at this; omega
  have hle2 : T * r + T ≤ b * T + L := by
    have := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hr)
    rw [Nat.succ_eq_add_one, Nat.mul_succ, mul_comm T b] at this; omega
  have a1 := prefix_entropy_ge R q h0 h1 hent hG hle1
  have a2 := prefix_entropy_ge R q h0 h1 hent hG hle2
  rw [labelPrefixEntropy_KT _ (Nat.zero_le _) hr _ rfl, labelPrefixEntropy_KT _ (Nat.zero_le _) hr _
    rfl, J_zero, J_zero] at a1
  rw [labelPrefixEntropy_KT _ le_rfl hr _ rfl, labelPrefixEntropy_KT _ le_rfl hr _ rfl,
    J_full, J_full] at a2
  unfold DG
  rw [Rb_entropy, hent]
  linarith

end Toeplitz
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
