import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SumRegion

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Harmonic
open VLSAInstance ThreeUsers
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
local instance ternaryPrime : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "J" => instK3 (2:ZMod 3) (by decide) (by decide)
def rot : Fin 3 → Fin 3 := ![1,2,0]

def rotated {L : ℕ} (s : DetSection J L) : DetSection J L where
  hL := s.hL
  toFun u := Matrix.of fun i j => s.toFun u (rot i) j
  ker_F u := by
    ext i j
    have h := congrFun (congrFun (s.ker_F u) 0) j
    simp [instK3,Matrix.mul_apply,Fin.sum_univ_three,rot] at h ⊢
    linear_combination h
  sec_G u := by
    ext i j;fin_cases i
    have h := congrFun (congrFun (s.ker_F u) 0) j
    have h' := congrFun (congrFun (s.sec_G u) 0) j
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp [instK3,Matrix.mul_apply,Fin.sum_univ_three,rot] at h h' ⊢
    linear_combination h' - h + s.toFun u 0 j*h3

theorem cyclic : ∀ R ∈ (J).R_ind, bound R ∧ bound (R ∘ rot) ∧
    bound (R ∘ rot ∘ rot) ∧ 18/11 ≤ R 0 + R 1 + R 2 := by
  intro R hR
  have h1 := (rates (p := 3) (by decide)).1 _ hR
  have h2 := lift_bound rot (fun _ s => thm_sumdiff_b_section (p := 3) (by decide)
    (rotated s)) _ hR
  have h3 := lift_bound (rot ∘ rot) (fun _ s => thm_sumdiff_b_section (p := 3) (by decide)
    (rotated (rotated s))) _ hR
  refine ⟨h1,h2,h3,?_⟩
  simp [bound,rot] at h1 h2 h3
  linarith

theorem ternary_kakeya : Kakeya.exponent (ZMod 3) = (J).R_Z_star ∧ 6/11 ≤ (J).R_Z_star := by
  let e := (Equiv.swap (0 : Fin 3) 2).trans (ZMod.finEquiv 3).toEquiv
  have hh : (3:ZMod 3) = 0 := by decide
  refine ⟨?_,(rates (by decide)).2⟩
  symm
  refine (Kakeya.affine J e ?_ ?_).2.1
  · intro v
    have he : e 0 = 2 ∧ e 1 = 1 ∧ e 2 = 0 := by unfold e;decide
    constructor
    · intro h
      have hz := congrFun h 0
      simp [instK3,Matrix.mulVec,dotProduct,Fin.sum_univ_three] at hz
      refine ⟨v 2,v 1-v 2,fun i => ?_⟩
      fin_cases i <;> simp [he.1,he.2.1,he.2.2]
      linear_combination hz - v 1*hh
    · rintro ⟨a,b,hv⟩
      ext i
      simp [instK3,Matrix.mulVec,dotProduct,Fin.sum_univ_three,hv,he.1,he.2.1,he.2.2]
      linear_combination (a+b)*hh
  · intro v _
    have he : e.symm 1 = 1 ∧ e.symm 0 = 2 := by unfold e;decide
    simp [instK3,Matrix.mulVec,dotProduct,Fin.sum_univ_three,he.1,he.2]
    linear_combination v 2*hh

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Harmonic
