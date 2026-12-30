import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Penalty
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n : ℕ} {q : ℝ}
noncomputable section

def fluct (q : ℝ) (a : Fin n → ℝ) (u : Word n) :=
  ∑ i, a i * ((if u i then 1 else 0)-q)

theorem fluct_second (hq : q ∈ Interior) (a : Fin n → ℝ) :
    ∑ u, (masks hq n).pmf u * (fluct q a u)^2 = (∑ i, (a i)^2)*(q*(1-q)) := by
  induction n with
  | zero => simp [fluct]
  | succ n ih =>
    let b (i : Fin n) := a (Fin.castAdd 1 i)
    let c := a (Fin.natAdd n (0 : Fin 1))
    have ht (u : Word n) (v : Bool) :
        fluct q a (Fin.append u (bit v)) = fluct q b u + c*((if v then 1 else 0)-q) := by
      rw [fluct,Fin.sum_univ_add]
      simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_one,fluct,b,c,bit]
    have he : (∑ i, (a i)^2) = (∑ i, (b i)^2) + c^2 := by
      rw [Fin.sum_univ_add,Fin.sum_univ_one]
    rw [mask_expectation,he]
    calc
      _ = ∑ u, ((masks hq n).pmf u * (fluct q b u)^2 +
          (masks hq n).pmf u * (c^2*(q*(1-q)))) := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [ht,Bool.false_eq_true,↓reduceIte]
        ring
      _ = _ := by rw [Finset.sum_add_distrib,ih,← Finset.sum_mul,ProbDist.sum_one]; ring

def prefixNoise (q : ℝ) (a : Fin n → ℝ) (j : ℕ) (u : Word n) :=
  ∑ i ∈ initial n j, a i * ((if u i then 1 else 0)-q)

theorem prefix_second (hq : q ∈ Interior) {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1)
    {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    ∑ u, (masks hq n).pmf u * (prefixNoise q a j u - prefixNoise q a k u)^2 ≤
      |(j:ℝ)-k| *(q*(1-q)) := by
  wlog h : k ≤ j generalizing j k
  · have he (u : Word n) : (prefixNoise q a j u - prefixNoise q a k u)^2 =
        (prefixNoise q a k u - prefixNoise q a j u)^2 := by ring
    simp_rw [he,abs_sub_comm (j:ℝ) k]
    exact this hk hj (by omega)
  let s := initial n j \ initial n k
  have hs := initial_mono n h
  have he (u : Word n) :
      prefixNoise q a j u - prefixNoise q a k u = fluct q (fun i => if i ∈ s then a i else 0) u := by
    simp only [prefixNoise,fluct,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,s,Finset.sum_sdiff_eq_sub hs]
  simp_rw [he]
  rw [fluct_second hq]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le))
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  simp only [ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hb (i) : (a i)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  apply le_trans (Finset.sum_le_sum (fun i _ => hb i))
  simp [s,Finset.card_sdiff_of_subset hs,initial_card hj,initial_card hk,Nat.cast_sub h]

end

run_cmd do
  for result in #[``fluct_second, ``prefix_second] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
