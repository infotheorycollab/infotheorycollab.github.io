import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.CodeEmbedding
import Lean.Util.CollectAxioms

/-! Truncation by the average energy and lifting to one extra spherical
coordinate. -/

open Finset
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

theorem spherical_lift_of_energy {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (V : α → EuclideanSpace ℝ (Fin m)) {h B L : ℝ} (hL : 0 < L)
    (hD : ∀ x y : α, x ≠ y → h ≤ ‖V x-V y‖^2)
    (hE : (∑ x, ‖V x‖^2) ≤ (Fintype.card α : ℝ)*B) :
    let S := (Finset.univ : Finset α).filter (fun x => ‖V x‖^2 ≤ L)
    (Fintype.card α : ℝ)*((L-B)/L) ≤ S.card ∧
    ∃ P : S → EuclideanSpace ℝ (Fin (m+1)),
      (∀ x, ‖P x‖ = 1) ∧
        ∀ x y, x ≠ y → ⟪P x,P y⟫_ℝ ≤ 1-h/(2*L) := by
  classical
  intro S
  let T := (Finset.univ : Finset α).filter (fun x => L < ‖V x‖^2)
  have hT : T = Finset.univ \ S := by ext x; simp [T,S,not_le]
  have hTc : T.card = Fintype.card α-S.card := by
    rw [hT,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  have hSle : S.card ≤ Fintype.card α := S.card_le_univ
  have hmarkov : (T.card : ℝ)*L ≤ (Fintype.card α : ℝ)*B := by
    calc
      _ = ∑ _x ∈ T, L := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, ‖V x‖^2 := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)
      _ ≤ ∑ x, ‖V x‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hE
  have hmarkov' : (Fintype.card α : ℝ)*((L-B)/L) ≤ S.card := by
    have hcast : (T.card : ℝ) = (Fintype.card α : ℝ)-S.card := by rw [hTc,Nat.cast_sub hSle]
    rw [hcast] at hmarkov
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hL).mpr
    linarith only [hmarkov]
  let v (x : S) := Real.sqrt (L-‖V x.val‖^2)
  let W (x : S) : EuclideanSpace ℝ (Fin (m+1)) :=
    WithLp.toLp 2 (Fin.cases (v x) (V x.val))
  let P (x : S) := (Real.sqrt L)⁻¹ • W x
  have hL' : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hscale : ‖(Real.sqrt L)⁻¹‖^2 = L⁻¹ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hL'.le),inv_pow,Real.sq_sqrt hL.le]
  have hW (x : S) : ‖W x‖^2 = L := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    simp only [W,PiLp.toLp_apply,Fin.cases_zero,Fin.cases_succ, v]
    rw [Real.sq_sqrt (sub_nonneg.mpr (Finset.mem_filter.mp x.property).2),
      ← EuclideanSpace.real_norm_sq_eq]
    ring
  have hP (x : S) : ‖P x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp only [P]
    rw [norm_smul,mul_pow,hscale,hW,one_pow,inv_mul_cancel₀ hL.ne']
  have hPdist (x y : S) (hxy : x ≠ y) : h/L ≤ ‖P x-P y‖^2 := by
    have hWD : ‖W x-W y‖^2 = (v x-v y)^2+‖V x.val-V y.val‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
      simp only [PiLp.sub_apply,W,PiLp.toLp_apply,Fin.cases_zero,Fin.cases_succ,
        EuclideanSpace.real_norm_sq_eq]
    rw [show P x-P y = (Real.sqrt L)⁻¹ • (W x-W y) by exact (smul_sub _ _ _).symm,
      norm_smul,mul_pow,hscale,hWD,div_eq_mul_inv,mul_comm h]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
    exact (hD _ _ (fun h => hxy (Subtype.ext h))).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨hmarkov',P,hP,fun x y hxy => ?_⟩
  have hP' := hPdist x y hxy
  rw [norm_sub_sq_real,hP,hP] at hP'
  rw [show h/(2*L) = (h/L)/2 by ring]
  linarith only [hP']

theorem perfect_hash_spherical_lift {n d : ℕ} (hn : 0 < n) (hk : 4 ≤ d+1)
    {C : Finset (Fin n → Fin (d+1))} (hC : IsPerfectHashCode (d+1) n C)
    (hM : d+1 ≤ C.card) {η s : ℝ} (hη : 0 < η) (hs : s < 1)
    (hsdist : 1-hanselDistance (d+1) C.card/((fkConstant (d+1)+2*η)*(n:ℝ)) ≤ s) :
    (C.card : ℝ)*(η/(fkConstant (d+1)/2+η)) ≤
      sphericalCodeMax (n*d+1) s := by
  classical
  let B := (n:ℝ)*(fkConstant (d+1)/2)
  let L := (n:ℝ)*(fkConstant (d+1)/2+η)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hfk := fkConstant_pos (show 0 < d+1 by omega)
  have hLb : 0 < fkConstant (d+1)/2+η := by linarith
  have hL : 0 < L := mul_pos hnp hLb
  obtain ⟨V,hD,hE⟩ := perfect_hash_code_embedding hk hC hM
  have hE' : (∑ x : C, ‖V x‖^2) ≤ (Fintype.card C : ℝ)*B := by simpa [B] using hE
  obtain ⟨hsize,P,hP,hinner⟩ := spherical_lift_of_energy V hL hD hE'
  let S := (Finset.univ : Finset C).filter (fun x => ‖V x‖^2 ≤ L)
  have hdim : (C.card : ℝ)*(η/(fkConstant (d+1)/2+η)) ≤ (S.card : ℝ) := by
    have hratio : (L-B)/L = η/(fkConstant (d+1)/2+η) := by
      dsimp [L,B]
      field_simp <;> ring
    simpa only [Fintype.card_coe,hratio] using hsize
  have hN : S.card ≤ sphericalCodeMax (n*d+1) s := by
    let e := S.equivFin.symm
    apply le_sphericalCodeMax hs (fun i => P (e i)) (fun i => hP (e i))
    intro i j hij
    have h := hinner (e i) (e j) (fun h => hij (e.injective h))
    have hL' : 2*L = (fkConstant (d+1)+2*η)*(n:ℝ) := by dsimp [L]; ring
    rw [hL'] at h
    exact h.trans hsdist
  exact hdim.trans (by exact_mod_cast hN)

run_cmd do
  for result in #[``spherical_lift_of_energy, ``perfect_hash_spherical_lift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
