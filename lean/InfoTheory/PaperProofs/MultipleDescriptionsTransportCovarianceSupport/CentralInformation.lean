import InfoTheory.Known.Certificates.MultipleDescriptionsGeneral
import InfoTheory.Known.Certificates.MultiterminalSourceCoding

/-! The central decoder's entropy cost in the relaxation converse. -/
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.MultipleDescriptionsGeneral
open InfoTheory.Problems.MultiterminalSourceCoding

variable {α β : Type} [Fintype α] [Fintype β]

theorem iid_coord_law (P : ProbDist α) {n : ℕ} (i : Fin n) :
    (iidDist P n).map (fun x => x i) = P := by
  classical
  apply probDist_eq_of_pmf
  intro a
  simpa [ProbDist.map] using iidDist_sum_coord P (fun b => if b = a then 1 else 0) i

/-- Keep the entropy of the joint message, instead of replacing it by the
logarithm of its alphabet size in the ordinary rate-distortion converse. -/
theorem rd_le_message_entropy (P : ProbDist α) (d : Distortion α β) {n : ℕ}
    (hn : 0 < n) {M : Type} [Fintype M] (enc : (Fin n → α) → M)
    (dec : M → Fin n → β) {D : ℝ}
    (hd : ∑ x, (iidDist P n).pmf x * blockDist d x (dec (enc x)) ≤ D) :
    (n : ℝ) * rateDistortion P d D ≤ shannonEntropy ((iidDist P n).map enc) := by
  let f := fun x => dec (enc x)
  let J := (iidDist P n).map (fun x => (x, f x))
  have hj : J.fst = iidDist P n := by
    unfold J
    rw [← map_fst_eq_fst, map_comp_eq]
    exact map_id_eq _
  have hjs : J.snd = ((iidDist P n).map enc).map dec := by
    unfold J
    rw [← map_snd_eq_snd, map_comp_eq, map_comp_eq]
    rfl
  have hinfo : mutualInfo J ≤ shannonEntropy ((iidDist P n).map enc) := by
    have hce := condEntropy_nonneg (J.map Prod.swap)
    unfold condEntropy at hce
    rw [shannonEntropy_swap, snd_map_swap] at hce
    have hs := shannonEntropy_map_le dec ((iidDist P n).map enc)
    rw [← hjs] at hs
    unfold mutualInfo
    linarith
  let Q := fun i : Fin n => J.map (fun xy => (xy.1 i, xy.2 i))
  have hq (i : Fin n) : (Q i).fst = P := by
    unfold Q
    rw [← map_fst_eq_fst, map_comp_eq]
    have he := iid_coord_law P i
    rw [← hj, ← map_fst_eq_fst, map_comp_eq] at he
    exact he
  let δ := fun i => expectedDist (Q i) d
  let w := fun _ : Fin n => (1 : ℝ) / n
  have hw (i : Fin n) : 0 ≤ w i := by unfold w; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw' : ∑ i, w i = 1 := by simp [w, hn'.ne']
  have hf (i : Fin n) : RDFeasible P d (δ i) := ⟨Q i, hq i, le_rfl⟩
  have hδ (i : Fin n) : δ i =
      ∑ x, (iidDist P n).pmf x * d.dist (x i) (f x i) := by
    unfold δ expectedDist Q J
    rw [map_comp_eq]
    exact (sum_pmf_mul_comp (iidDist P n) (fun x => (x i, f x i))
      (fun ab => d.dist ab.1 ab.2)).symm
  have hD : ∑ i, w i * δ i ≤ D := by
    apply le_trans _ hd
    apply le_of_eq
    simp_rw [hδ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold blockDist
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w, f]
    ring
  have hr := (rateDistortion_antitone (rdFeasible_sum P d w δ hw hw' hf) hD).trans
    (rd_sum_le P d w δ hw hw' hf)
  have hr' : rateDistortion P d D ≤ ∑ i, w i * mutualInfo (Q i) :=
    hr.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (rateDistortion_le_mutualInfo (hq i) le_rfl) (hw i))
  unfold w at hr'
  rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul, le_div_iff₀ hn', mul_comm] at hr'
  exact hr'.trans ((iid_sum_mutualInfo_le P n J hj).trans hinfo)

run_cmd do
  for result in [``iid_coord_law, ``rd_le_message_entropy] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
