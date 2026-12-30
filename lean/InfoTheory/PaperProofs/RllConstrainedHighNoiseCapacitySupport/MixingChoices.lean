import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MixingWindow

/-! Uniform controls for the prescribed interval of choices in each
of the first q−1 blocks, and for the forced final offset. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

variable {L q v : ℕ} {c : ℝ}

lemma uniform_single (g : Fin (L+1) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (i : Fin (L+1)) : g i / ((L:ℝ)+1) ≤ av ProbDist.uniform g := by
  apply le_trans _ (single_le_sum (f := fun u => (ProbDist.uniform (α := Fin (L+1))).pmf u*g u)
    (fun u _ => mul_nonneg (ProbDist.uniform.nonneg _) (hg _)) (mem_univ i))
  simp [ProbDist.uniform]
  exact le_of_eq (by ring)

lemma uniform_portion (g : Fin (L+1) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hc : 0 ≤ c) (hq : 1 ≤ q) (hL : 8*q ≤ L) (hu : 4*v ≤ 3*(q*L))
    (h : ∀ u : Fin (L+1), v ≤ q*u.val → 4*(q*u.val) ≤ 4*v+L → c ≤ g u) :
    1/(8*(q:ℝ))*c ≤ av ProbDist.uniform g := by
  let b := permittedStart v q
  let w := L/(8*q)
  have he (i : Fin (w+1)) := mix_choice hq hL hu (b+i.val) (by unfold b; omega)
    (by change b+i.val ≤ b+w; omega)
  let e : Fin (w+1) → Fin (L+1) := fun i => ⟨b+i.val,Nat.lt_succ_of_le (he i).1⟩
  have hin : Function.Injective e := by
    intro i j hh
    have hx : b+i.val = b+j.val := congrArg Fin.val hh
    exact Fin.ext (by omega)
  have hs : (∑ i : Fin (w+1), c) ≤ ∑ i : Fin (L+1), g i := by
    calc
      _ ≤ ∑ i : Fin (w+1), g (e i) := sum_le_sum fun i _ =>
        h (e i) (he i).2.1 (he i).2.2
      _ = ∑ i ∈ univ.image e, g i := (sum_image (f := g) hin.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hg _)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at hs
  have hd : L+1 ≤ (8*q)*(w+1) := by
    have h1 := Nat.mod_add_div L (8*q)
    have h2 := Nat.mod_lt L (show 0 < 8*q by omega)
    rw [Nat.mul_add,Nat.mul_one]
    unfold w
    omega
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have he' : (L:ℝ)+1 ≤ (8*q)*((w:ℝ)+1) := by exact_mod_cast hd
  unfold av
  simp only [ProbDist.uniform,Fintype.card_fin,Nat.cast_succ,← mul_sum]
  rw [one_div,inv_mul_eq_div,one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    c*((L:ℝ)+1) ≤ c*(8*q*(w+1:ℝ)) := mul_le_mul_of_nonneg_left he' hc
    _ = ((w:ℝ)+1)*c*(8*q:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

end
run_cmd do
  for result in #[``uniform_single, ``uniform_portion] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
