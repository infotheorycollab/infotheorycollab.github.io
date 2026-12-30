import Mathlib.Analysis.SpecificLimits.Basic
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoDeriv

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
open Real Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

/-- Index zero corresponds to the first even moment. -/
def Law.m (L : Law) (k : ℕ) := ∑ i, L.w.pmf i * (L.D i ^ 2) ^ (k+1)
def Ratio (L M : Law) := ∀ k l : ℕ, k ≤ l → M.m l * L.m k ≤ M.m k * L.m l
def Separated (L M : Law) := ∀ i j, 0 < L.w.pmf i → 0 < M.w.pmf j →
  0 < L.D i → 0 < M.D j → M.D j ≤ L.D i

variable {L M : Law} {x y : ℝ}
lemma Law.mpos (h : L.live) (k : ℕ) : 0 < L.m k := by
  obtain ⟨i,hi,hd⟩ := h
  exact Finset.sum_pos' (fun j _ => mul_nonneg (L.w.nonneg j) (pow_nonneg (sq_nonneg _) _))
    ⟨i,Finset.mem_univ _,mul_pos hi (pow_pos (sq_pos_of_pos hd) _)⟩

lemma ratio_iff (h : L.live) : Ratio L M ↔ Antitone fun k => M.m k / L.m k := by
  unfold Ratio Antitone
  exact ⟨fun hh _ _ hkl => (div_le_div_iff₀ (Law.mpos h _) (Law.mpos h _)).mpr (hh _ _ hkl),
    fun hh _ _ hkl => (div_le_div_iff₀ (Law.mpos h _) (Law.mpos h _)).mp (hh hkl)⟩

lemma power_cross {k l : ℕ} (hx : 0 ≤ x) (h : x ≤ y) (hkl : k ≤ l) :
    x^l * y^k ≤ x^k * y^l := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [pow_add,pow_add,mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _)
    (mul_nonneg (pow_nonneg hx _) (pow_nonneg (hx.trans h) _))

lemma Separated.ratio (h : Separated L M) : Ratio L M := by
  intro k l hkl
  unfold Law.m
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases (L.w.nonneg i).eq_or_lt with a|a
  · simp [← a]
  rcases (M.w.nonneg j).eq_or_lt with b|b
  · simp [← b]
  rcases (L.mem i).1.eq_or_lt with c|c
  · simp [← c]
  rcases (M.mem j).1.eq_or_lt with d|d
  · simp [← d]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (M.w.pmf j) ((M.D j ^ 2) ^ (k+1))]
  exact mul_le_mul_of_nonneg_left
    (power_cross (sq_nonneg _) (pow_le_pow_left₀ d.le (h i j a b c d) 2)
      (Nat.succ_le_succ hkl)) (mul_nonneg b.le a.le)

lemma Law.series (L : Law) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasSum (fun k => L.m k * bias x ^ k) (L.K x) := by
  have hi : ∀ i ∈ Finset.univ, HasSum
      (fun k : ℕ => L.w.pmf i * (L.D i ^ 2) ^ (k+1) * bias x ^ k)
      (L.w.pmf i * curv (L.D i) x) := by
    intro i _
    have h := (hasSum_geometric_of_lt_one (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (bias_lt (L.mem i) hx)).mul_left (L.w.pmf i * L.D i ^ 2)
    unfold curv bias
    simp only [div_eq_mul_inv,← mul_assoc]
    convert h using 1
    ext n
    rw [mul_pow,pow_succ]
    ring
  simpa only [Law.m, Law.K, Finset.sum_apply,Finset.sum_mul] using hasSum_sum hi

lemma Law.Kpos (h : L.live) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < L.K x := by
  obtain ⟨i,a,b⟩ := h
  exact Finset.sum_pos' (fun j _ => mul_nonneg (L.w.nonneg j)
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (bias_lt (L.mem j) hx).le)))
    ⟨i,Finset.mem_univ _,mul_pos a (div_pos (sq_pos_of_pos b) (sub_pos.mpr (bias_lt (L.mem i) hx)))⟩

lemma Law.Khalf (L : Law) : L.K (1/2) = L.m 0 := by
  norm_num [Law.K,Law.m,curv,bias]

lemma Ratio.Kle (h : Ratio L M) (hl : L.live) (hm : M.m 0 ≤ L.m 0)
    (hx : x ∈ Ioo (0:ℝ) 1) : M.K x ≤ L.K x := by
  apply hasSum_le _ (M.series hx) (L.series hx)
  intro k
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sq_nonneg _) _)
  exact le_of_mul_le_mul_right ((h 0 k (Nat.zero_le _)).trans
    ((mul_le_mul_of_nonneg_right hm (Law.mpos hl k).le).trans_eq (mul_comm _ _))) (Law.mpos hl _)

private lemma pair_bound (h : Ratio L M) (hx : 0 ≤ x) (hxy : x ≤ y) (k l : ℕ) :
    M.m k * y^k * (L.m l * x^l) + M.m l * y^l * (L.m k * x^k) ≤
    L.m k * y^k * (M.m l * x^l) + L.m l * y^l * (M.m k * x^k) := by
  rcases le_total k l with a|a
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (h k l a))
      (sub_nonneg.mpr (power_cross hx hxy a))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (h l k a))
    (sub_nonneg.mpr (power_cross hx hxy a))]

private lemma swap_sum (s : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ k ∈ s, ∑ l ∈ s, (f k * g l + f l * g k)) =
    2 * ((∑ k ∈ s, f k) * ∑ k ∈ s, g k) := by
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,two_mul]

lemma Ratio.Kcross (h : Ratio L M) (hx : x ∈ Ioo (0:ℝ) (1/2))
    (hy : y ∈ Ioo (0:ℝ) (1/2)) (hxy : x ≤ y) :
    M.K x * L.K y ≤ L.K x * M.K y := by
  have ax : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have ay : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  apply le_of_tendsto_of_tendsto
    ((M.series ax).tendsto_sum_nat.mul (L.series ay).tendsto_sum_nat)
    ((L.series ax).tendsto_sum_nat.mul (M.series ay).tendsto_sum_nat)
  refine Eventually.of_forall fun n => ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← swap_sum, ← swap_sum]
  have hb : bias y ≤ bias x := by unfold bias; nlinarith [hx.2,hy.2]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    pair_bound h (sq_nonneg _) hb i j

open Lean in
run_cmd do
  for n in #[``ratio_iff, ``Separated.ratio, ``Law.series, ``Law.Khalf, ``Law.Kpos, ``Ratio.Kle, ``Ratio.Kcross] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
end
