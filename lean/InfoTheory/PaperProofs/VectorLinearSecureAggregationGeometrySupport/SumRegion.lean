import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ThreeUsers
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.AffineCode

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Harmonic
open VLSAInstance ThreeUsers
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h0 : (2:ZMod p) ≠ 0} {h1 : (2:ZMod p) ≠ 1}
local notation "J" => instK3 (2:ZMod p) h0 h1

def bound (R : Fin 3 → ℝ) := 6 ≤ 4*R 0+3*R 1+4*R 2 ∧ 8/5 ≤ R 0+R 1+R 2

lemma lift_bound {F : Type} [Field F] [Fintype F] [DecidableEq F] {I : VLSAInstance F 1 1 3}
    (σ : Fin 3 → Fin 3) (hs : ∀ L (s : DetSection I L), bound (s.coordEntropyVec ∘ σ)) :
    ∀ R ∈ I.R_ind, bound (R ∘ σ) := by
  have hc : IsClosed {R : Fin 3 → ℝ | bound (R ∘ σ)} := by
    change IsClosed ({R : Fin 3 → ℝ | 6 ≤ 4*R (σ 0)+3*R (σ 1)+4*R (σ 2)} ∩
      {R : Fin 3 → ℝ | 8/5 ≤ R (σ 0)+R (σ 1)+R (σ 2)})
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  rw [prop_foundations_a_ind]
  rintro R ⟨x,hx,hle⟩
  have hh : bound (x ∘ σ) := closure_minimal (show I.H_set ⊆ {R | bound (R ∘ σ)} from
    by rintro _ ⟨L,s,rfl⟩;exact hs L s) hc hx
  unfold bound at *
  simp only [Function.comp_apply] at *
  constructor <;> linarith [hle (σ 0),hle (σ 1),hle (σ 2)]

theorem rates (hp : 3 ≤ p) : (∀ R ∈ (J).R_ind, bound R) ∧ 6/11 ≤ (J).R_Z_star := by
  have hb : ∀ R ∈ (J).R_ind, bound R := lift_bound id (fun _ s => thm_sumdiff_b_section hp s)
  refine ⟨hb,le_csInf ?_ ?_⟩
  · refine ⟨1,?_⟩
    have hx : vertex 0 ∈ (J).R_ind := R_lin_sub_R_ind _ (P_bin_sub_R_lin _ (pair _ _ _ 0))
    rw [prop_foundations_a_ind] at hx ⊢
    obtain ⟨x,hx,h⟩ := hx
    exact ⟨x,hx,fun i => (h i).trans (by unfold vertex indicatorVec;split <;> norm_num)⟩
  · intro r hr
    have hh := (hb (fun _ => r) hr).1
    linarith

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {I : VLSAInstance F 1 1 3}
lemma member {L : ℕ} (s : DetSection I L) : s.coordEntropyVec ∈ I.R_ind := by
  rw [prop_foundations_a_ind]
  exact ⟨_,subset_closure ⟨L,s,rfl⟩,fun _ => le_rfl⟩

lemma symmetric_lt {c : ℝ} {R : Fin 3 → ℝ} (hr : R ∈ I.R_ind) (h : ∀ i, R i < c) :
    I.R_Z_star < c := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ R Finset.univ_nonempty
  have hm : (fun _ => R i) ∈ I.R_ind := by
    rw [prop_foundations_a_ind] at hr ⊢
    obtain ⟨x,hx,hle⟩ := hr
    exact ⟨x,hx,fun j => (hle j).trans (hi j (Finset.mem_univ _))⟩
  have hb : BddBelow {t : ℝ | (fun _ => t) ∈ I.R_ind} :=
    ⟨0,fun _ ht => (prop_foundations_b I ht).1 0⟩
  exact (csInf_le hb hm).trans_lt (h i)

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Harmonic
