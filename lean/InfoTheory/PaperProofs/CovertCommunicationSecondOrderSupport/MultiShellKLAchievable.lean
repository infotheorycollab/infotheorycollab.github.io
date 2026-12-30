import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellBook
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellSelection
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellReliability

/-! Theorem 1, Step 1. Achievability for each point of the optimal face. -/
open InfoTheory InfoTheory.Bridge Real Finset Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

private theorem message_growth {M : ℕ → ℕ} {D B : ℝ}
    (hd : 0 < D) (hm : Tendsto M atTop atTop)
    (hM : Tendsto (fun n : ℕ => (log (M n) - D * √n) / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 B)) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^4 ≤ (M n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log n / (n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hm.eventually (eventually_gt_atTop 0),
    hlog.eventually (gt_mem_nhds zero_lt_one), hM.eventually (lt_mem_nhds (sub_one_lt B)),
    ht.eventually (eventually_ge_atTop ((5-B)/D))] with n hn hmn hl hme ht'
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hp' : (0:ℝ) < M n := by exact_mod_cast hmn
  have ht₀ : 0 < (n:ℝ)^(1/4:ℝ) := by positivity
  apply (log_le_log_iff (by positivity) hp').mp
  rw [log_pow]
  push_cast
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp ht') ht₀.le
  rw [← mul_assoc, ← Real.rpow_add hp, show (1/4:ℝ)+1/4 = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow] at h
  linarith only [h,(div_lt_iff₀ ht₀).mp hl,(lt_div_iff₀ ht₀).mp hme]

universe u
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] {Y : Type u} [Fintype Y]

theorem multiShell_achievable (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hP : ∀ y, 0 < (P none).pmf y) (hQ : ∀ z, 0 < (Q none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    {b : I → ℝ} {c s ε : ℝ} {g : H}
    (hs : 0 < s) (hc : 0 < c) (hg : ‖g‖ = 1)
    (hb : b ∈ compositionFace u (fun i => trueRowMean (P none) (P (some i))) c g s)
    (he : 0 < ε) (he' : ε < 1)
    (hBE : 0 < ∑ i, b i * trueRowVar (P none) (P (some i)) →
      ∃ C > 0, PetrovIndependentRows.{u} C) :
    let B := gaussQinv (1-ε) * √(∑ i, b i * trueRowVar (P none) (P (some i)))
    let E := ∑ i, b i * trueRowMean (Q none) (Q (some i))
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ k m : ℕ,
      |(log ((m+1:ℕ):ℝ) - s/c * √(n:ℝ)) / (n:ℝ)^(1/4:ℝ) - B| < η ∧
      log ((k+1:ℕ):ℝ) < (max (E-s/c) 0 + η) * √(n:ℝ) ∧
      (E < s/c → k = 0) ∧
      ∃ (enc : Fin (k+1) → Fin (m+1) → Fin n → Option I)
        (dec : Fin (k+1) → (Fin n → Y) → Fin (m+1)),
        (∀ a j, (∑ y, if dec a y ≠ j then (trueWordLaw (P ∘ enc a j)).pmf y else 0) ≤ ε) ∧
        ∃ x : Fin n → Option I,
          (∀ i, (univ.filter fun j => x j = some i).card = multiRoundedCount b n i) ∧
          finiteTV (multiWardenMixture Q (Function.uncurry enc)).pmf
            (permutedRows (Q ∘ x)).pmf ≤ 4/(n:ℝ)^4 := by
  intro B E η hη
  let d := fun i => trueRowMean (P none) (P (some i))
  let e := fun i => trueRowMean (Q none) (Q (some i))
  let v := fun i => trueRowVar (P none) (P (some i))
  let γ := multiShellGamma b d v ε
  let M := fun n : ℕ => ⌊exp (γ n) / (n:ℝ)^13⌋₊
  let K := fun n => multiLeastKey (M n) (multiRoundedSum b e n + 2 * (n:ℝ)^(3/8:ℝ))
  have hd : (∑ i, b i*d i) = s/c := hb.2.2
  have hd₀ : 0 < ∑ i, b i*d i := hd.symm ▸ div_pos hs hc
  have hD : 0 < 1 + ∑ i, b i := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun i _ => hb.1 i)
  obtain ⟨_,hmiss⟩ := multiShell_reliability P hP b hb.1 he he' hBE gaussQinv_cdf
    (multiFalsePass_sparse (P none) P hP)
  obtain ⟨ht,hM,hm,hsize,hK,h1⟩ := multiShell_sizes b d v e hb.1 hd₀ he he'
  have hB : √(∑ i, b i * v i) * gaussQinv (1-ε) = B := mul_comm _ _
  rw [hd,hB] at hm
  rw [hd] at hK h1
  have hsingle : ∀ᶠ n : ℕ in atTop, E < s/c → K n = 1 := by
    by_cases h : E < s/c
    · exact (h1 h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop 2),
    message_growth hd₀ ht hM, hm.eventually (Metric.ball_mem_nhds B hη),
    hK.eventually (gt_mem_nhds (lt_add_of_pos_right (max (E-s/c) 0) hη)), hsize, hsingle,
    multiShell_round hs hg hb, multiShell_selection P Q hP hQ hD, hmiss]
    with n hn hmn hgrowth hml hku hk hsingle' hr hsel ht'
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨x,hx⟩ := multiShell_word (multiRoundedCount b n) (n := n) hr.1
  have hw : (∑ i, (multiRoundedCount b n i:ℝ)) ≤ (1+∑ i, b i) * √n :=
    hr.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have htrue := (ht' x hx).1
  have hx' := hsel x
  dsimp only at hx'
  simp only [hx] at hx'
  change 2 ≤ M n at hmn
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show M n ≠ 0 by omega)
  change M n = j+1 at hj
  have hkey : multiRoundedSum b e n + 2 * (n:ℝ)^(3/8:ℝ) ≤
      log ((K n * (j+1):ℕ):ℝ) := by rw [← hj]; exact hk.2.1
  obtain ⟨X,havg,htv⟩ := hx' hw (γ n) (K n) j hk.1 hj.ge hkey
  have hj' : (n:ℝ)^4 ≤ ((j+1:ℕ):ℝ) := by rw [← hj]; exact hgrowth
  obtain ⟨k,m,hkc,hmc,enc,dec,herr,hcov⟩ :=
    multiShell_book P Q x hn hk.1 (by omega : 2 ≤ j+1) hj' (γ n) ε X htrue havg htv
  refine ⟨k,m,?_,?_,?_,enc,dec,herr,x,hx,hcov⟩
  · rw [hmc, ← hj]
    rw [← Real.dist_eq]
    exact hml
  · exact (log_le_log (by positivity) (Nat.cast_le.mpr hkc)).trans_lt
      ((div_lt_iff₀ (Real.sqrt_pos.mpr hn')).mp hku)
  · intro h
    have hs' := hsingle' h
    change k+1 ≤ K n at hkc
    omega

theorem multiShell_kl_achievable (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hP : ∀ y, 0 < (P none).pmf y) (hQ : ∀ z, 0 < (Q none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    {b : I → ℝ} {c s ε : ℝ} {g : H}
    (hs : 0 < s) (hc : 0 < c) (hg : ‖g‖ = 1)
    (hb : b ∈ compositionFace u (fun i => trueRowMean (P none) (P (some i))) c g s)
    (he : 0 < ε) (he' : ε < 1)
    (hBE : 0 < ∑ i, b i * trueRowVar (P none) (P (some i)) →
      ∃ C > 0, PetrovIndependentRows.{u} C) :
    let B := gaussQinv (1-ε) * √(∑ i, b i * trueRowVar (P none) (P (some i)))
    let E := ∑ i, b i * trueRowMean (Q none) (Q (some i))
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ k m : ℕ,
      |(log ((m+1:ℕ):ℝ) - s/c * √(n:ℝ)) / (n:ℝ)^(1/4:ℝ) - B| < η ∧
      log ((k+1:ℕ):ℝ) < (max (E-s/c) 0 + η) * √(n:ℝ) ∧
      (E < s/c → k = 0) ∧
      ∃ (enc : Fin (k+1) → Fin (m+1) → Fin n → Option I)
        (dec : Fin (k+1) → (Fin n → Y) → Fin (m+1)),
        (∀ a j, (∑ y, if dec a y ≠ j then (trueWordLaw (P ∘ enc a j)).pmf y else 0) ≤ ε) ∧
        klNats (multiWardenMixture Q (Function.uncurry enc)) (iidDist (Q none) n) ≤ s^2/2 := by
  intro B E η hη
  filter_upwards [multiShell_achievable P Q hP hQ H u hs hc hg hb he he' hBE η hη,
    multiShell_kl_after_pruning Q hQ H u hu hs hg hb] with n h hkl
  obtain ⟨k,m,hm,hk,h1,enc,dec,herr,x,hx,htv⟩ := h
  exact ⟨k,m,hm,hk,h1,enc,dec,herr,hkl x hx _ htv⟩

open Lean in
run_cmd do
  for decl in [``multiShell_achievable, ``multiShell_kl_achievable] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
