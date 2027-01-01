import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.CodeInstance
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Quadratics
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [DecidableEq F] [Fintype F] {m K : ℕ} (e : Fin K ≃ (Fin m → F))

def evaluate : evalRM2 F m →ₗ[F] (Fin K → F) where
  toFun x i := x.val (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def message : (Fin K → F) →ₗ[F] F where
  toFun c := c (e.symm 0) + ∑ i : Fin m,c (e.symm (Pi.single i 1))
  map_add' _ _ := by simp [Finset.sum_add_distrib]; ring
  map_smul' _ _ := by simp [mul_add,Finset.mul_sum]

theorem realize (hm : 1 ≤ m) (h2 : Fintype.card F = 2 → 3 ≤ m)
    (h3 : Fintype.card F = 3 → 2 ≤ m) :
    ∃ I : VLSAInstance F (K - Module.finrank F (evalRM2 F m)) 1 K,
      (∀ c, I.F.mulVec c = 0 ↔ (c ∘ e.symm) ∈ evalRM2 F m) ∧
      (∀ c, I.G.mulVec c 0 = c (e.symm 0) + ∑ i : Fin m,c (e.symm (Pi.single i 1))) := by
  have hi : Function.Injective (evaluate e) := by
    intro u v huv
    apply Subtype.ext; ext x
    obtain ⟨i,rfl⟩ := e.surjective x
    exact congrFun huv i
  have hc (k) : Pi.single k 1 ∉ LinearMap.range (evaluate e) := by
    rintro ⟨P,hP⟩
    have hn : P.val ≠ 0 := by
      intro hz
      have h := congrFun hP k
      change P.val (e k) = (Pi.single k 1 : Fin K → F) k at h
      simp [hz] at h
    have hs : (Finset.univ.filter fun v => P.val v ≠ 0) ⊆ {e k} := by
      intro v hv
      obtain ⟨i,rfl⟩ := e.surjective v
      have h : i = k := by
        by_contra h
        exact (Finset.mem_filter.mp hv).2 ((congrFun hP i).trans (Pi.single_eq_of_ne h _))
      simp [h]
    have hw := Finset.card_le_card hs
    rw [Finset.card_singleton] at hw
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    by_cases he : Fintype.card F = 2
    · have ht := (evalRM2_min_weight_binary he m (by have := h2 he;omega) _ P.property hn).trans hw
      have hu := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ m-2 by have := h2 he;omega)
      omega
    have ht := (evalRM2_min_weight_ge3 (show 3 ≤ Fintype.card F by omega) m hm _ P.property hn).trans hw
    by_cases hq3 : Fintype.card F = 3
    · have hu := Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card F)
        (show 1 ≤ m-1 by have := h3 hq3;omega)
      rw [show Fintype.card F - 2 = 1 by omega,one_mul] at ht;rw [pow_one] at hu;omega
    have := Nat.le_mul_of_pos_right (Fintype.card F - 2)
      (pow_pos (show 0 < Fintype.card F by omega) (m-1))
    omega
  let j : Fin m := ⟨0,hm⟩
  let P : evalRM2 F m := ⟨fun v => v j,Submodule.subset_span (Or.inl (Or.inr ⟨j,rfl⟩))⟩
  have he : message e (evaluate e P) = 1 := by simp [message,evaluate,P,Pi.single_apply]
  obtain ⟨I,hk,hg⟩ := prescribed_instance (evaluate e) (message e) hi hc P he rfl
  refine ⟨I,fun c => ?_,hg⟩
  rw [hk]
  constructor
  · rintro ⟨x,rfl⟩
    simpa [Function.comp_def,evaluate] using x.property
  intro hx
  exact ⟨⟨_,hx⟩,by ext;simp [evaluate]⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem five_dimension : Module.finrank (ZMod 5) (evalRM2 (ZMod 5) 1) = 3 := by
  let f : (Fin 3 → ZMod 5) →ₗ[ZMod 5] ((Fin 1 → ZMod 5) → ZMod 5) :=
    { toFun := fun c x => c 0 + c 1*x 0 + c 2*x 0*x 0
      map_add' := by intro x y;ext;simp;ring
      map_smul' := by intro z x;ext;simp;ring }
  have he : evalRM2 (ZMod 5) 1 = LinearMap.range f := by
    ext q
    rw [mem_evalRM2_iff,LinearMap.mem_range]
    constructor
    · rintro ⟨c,a,b,h⟩
      exact ⟨![c,a 0,b 0 0],by ext x;simpa [f,mul_assoc] using (h x).symm⟩
    rintro ⟨c,rfl⟩
    exact ⟨c 0,fun _ => c 1,fun _ _ => c 2,by intro x;simp [f,mul_assoc]⟩
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c h
    have hh (x : ZMod 5) : c 0+c 1*x+c 2*x*x=0 := congrFun h (fun _ => x)
    have ha := (by decide : ∀ a b d : ZMod 5,a+b*0+d*0*0=0 → a+b*1+d*1*1=0 →
      a+b*2+d*2*2=0 → a=0 ∧ b=0 ∧ d=0) _ _ _ (hh 0) (hh 1) (hh 2)
    ext i;fin_cases i <;> exact (by first | exact ha.1 | exact ha.2.1 | exact ha.2.2)
  rw [he,LinearMap.finrank_range_of_inj hi,Module.finrank_fin_fun]

theorem sharp :
    ∃ I : VLSAInstance (ZMod 5) 2 1 5,
      (fun _ => (1:ℝ)/2) ∈ I.R_lin_single 2 ∧ I.R_Z_lin_star = 1/2 ∧ 3/5 ≤ I.R_Z_bin_star ∧
      I.P_bin ⊂ I.R_lin := by
  let e : Fin 5 ≃ (Fin 1 → ZMod 5) := Fintype.equivOfCardEq (by simp [ZMod.card])
  have hx := realize e (by decide) (by decide) (by decide)
  rw [five_dimension] at hx
  obtain ⟨I,hk,hg⟩ := hx
  obtain ⟨hs,_,hl,_,hb⟩ := thm_binary_benchmarks_a I e (by decide) hk hg
  have hr := hb ⟨by decide,by decide⟩
  norm_num [ZMod.card] at hs hl hr
  refine ⟨I,hs,hl,by linarith,P_bin_sub_R_lin I,fun h => ?_⟩
  have he := Set.Subset.antisymm (P_bin_sub_R_lin I) h
  have hf : I.R_Z_bin_star = I.R_Z_lin_star := by unfold VLSAInstance.R_Z_bin_star VLSAInstance.R_Z_lin_star;rw [he]
  change I.R_Z_lin_star = 1/2 at hl
  linarith
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Quadratics
