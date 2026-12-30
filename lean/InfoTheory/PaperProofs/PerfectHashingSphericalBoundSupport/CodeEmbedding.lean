import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.AnchorAverage
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.EmbeddingBound
import Lean.Util.CollectAxioms

/-! Stacking the symbol embeddings of a perfect hash code gives its Euclidean
distance and average energy bounds. -/

open Finset InfoTheory
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

/-- The minimum squared distance supplied by weighted Hansel covering. -/
noncomputable def hanselDistance (k M : ℕ) : ℝ :=
  (1-(k-2 : ℕ)/(M:ℝ))^(k-3)*log2 ((M-(k-2) : ℕ) : ℝ)

theorem perfect_hash_code_embedding {n d : ℕ} (hk : 4 ≤ d+1)
    {C : Finset (Fin n → Fin (d+1))} (hC : IsPerfectHashCode (d+1) n C)
    (hM : d+1 ≤ C.card) :
    ∃ V : C → EuclideanSpace ℝ (Fin (n*d)),
      (∀ x y : C, x ≠ y → hanselDistance (d+1) C.card ≤ ‖V x-V y‖^2) ∧
      (∑ x : C, ‖V x‖^2) ≤ (C.card : ℝ)*((n:ℝ)*(fkConstant (d+1)/2)) := by
  classical
  let k := d+1
  let f (i : Fin n) := symbolMass C i
  let S (i : Fin n) := (Finset.univ : Finset (Fin k)).filter (fun a => 0 < f i a)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hF (i : Fin n) (a : Fin k) : 0 ≤ f i a := symbolMass_nonneg C i a
  have hF1 (i : Fin n) : ∑ a, f i a = 1 := sum_symbolMass_univ hCne i
  have hex (i : Fin n) : ∃ z : S i → EuclideanSpace ℝ (Fin d),
      (∀ a b : S i, pairWeight k (f i) a.val b.val ≤ ‖z a-z b‖^2) ∧
      (∑ a : S i, f i a.val*‖z a‖^2) ≤ fkConstant k/2 := by
    obtain ⟨z,hd,hE⟩ := supported_hash_embedding hk (f i) (hF i) (hF1 i)
    exact ⟨z,hd,hE.trans (symmetric_embedding_energy_bound hk _ (hF i) (hF1 i))⟩
  choose z hdist hE using hex
  let sym (i : Fin n) (x : C) : S i :=
    ⟨x.val i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,symbolMass_pos_of_mem x.property i⟩⟩
  let W (x : C) : EuclideanSpace ℝ (Fin n × Fin d) :=
    WithLp.toLp 2 (fun a => z a.1 (sym a.1 x) a.2)
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv : Fin n × Fin d ≃ Fin (n*d))
  let V (x : C) : EuclideanSpace ℝ (Fin (n*d)) := U (W x)
  have hWnorm (x : C) :
      ‖V x‖^2 = ∑ i, ‖z i (sym i x)‖^2 := by
    simp only [V, LinearIsometryEquiv.norm_map,EuclideanSpace.real_norm_sq_eq,W,PiLp.toLp_apply,
      Fintype.sum_prod_type]
  have hWdist (x y : C) :
      ‖V x-V y‖^2 = ∑ i, ‖z i (sym i x)-z i (sym i y)‖^2 := by
    rw [show V x-V y = U (W x-W y) by exact (U.map_sub _ _).symm]
    simp only [LinearIsometryEquiv.norm_map,EuclideanSpace.real_norm_sq_eq,W,PiLp.sub_apply,
      PiLp.toLp_apply,Fintype.sum_prod_type]
  refine ⟨V,?_,?_⟩
  · intro x y hxy
    rw [hWdist]
    exact (weighted_hansel_distance hk hC hM x.property y.property
      (fun h => hxy (Subtype.ext h))).trans
      (Finset.sum_le_sum fun i _ => hdist i (sym i x) (sym i y))
  · have hcoord (i : Fin n) : (∑ x : C, ‖z i (sym i x)‖^2) ≤ (C.card : ℝ)*(fkConstant k/2) := by
      let g (a : Fin k) : ℝ := if h : a ∈ S i then ‖z i ⟨a,h⟩‖^2 else 0
      have hgo (x : C) : g (x.val i) = ‖z i (sym i x)‖^2 := dif_pos (sym i x).property
      have hg (a : Fin k) : f i a*g a = if a ∈ S i then f i a*g a else 0 := by
        by_cases h : a ∈ S i <;> simp [g,h]
      have hsum : (∑ a, f i a*g a) = ∑ a : S i, f i a.val*‖z i a‖^2 := by
        calc
          _ = ∑ a, (if a ∈ S i then f i a*g a else 0) :=
            Finset.sum_congr rfl fun a _ => hg a
          _ = ∑ a ∈ S i, f i a*g a := by
            rw [← Finset.sum_filter]
            have he : Finset.univ.filter (fun a => a ∈ S i) = S i := by ext a; simp
            rw [he]
          _ = ∑ a : S i, f i a.val*g a.val :=
            (Finset.sum_coe_sort (S i) (fun a => f i a*g a)).symm
          _ = _ := Finset.sum_congr rfl fun a _ => by dsimp only [g]; rw [dif_pos a.property]
      calc
        _ = ∑ x : C, g (x.val i) := Finset.sum_congr rfl fun x _ => (hgo x).symm
        _ = (C.card : ℝ)*(∑ a, f i a*g a) := by
          rw [Finset.sum_coe_sort C (fun x : Fin n → Fin k => g (x i))]
          exact symbolMass_expect hCne i g
        _ ≤ _ := by rw [hsum]; exact mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _)
    simp_rw [hWnorm]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun i _ => hcoord i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, k]; ring)

run_cmd do
  for result in #[``perfect_hash_code_embedding] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
