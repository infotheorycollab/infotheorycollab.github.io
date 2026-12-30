import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AttainableReflection
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorDual

/-! Dualizing the cross maps exchanges transmit and receive dimensions.
This accounts for both orderings of the antenna counts. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection

variable {K M N : ℕ}

def transposeLink (f : Vec N →ₗ[ℂ] Vec M) : Vec M →ₗ[ℂ] Vec N :=
  (dotProductEquiv ℂ (Fin N)).symm.toLinearMap.comp
    (f.dualMap.comp (dotProductEquiv ℂ (Fin M)).toLinearMap)

theorem transposeLink_pair (f : Vec N →ₗ[ℂ] Vec M) (u : Vec M) (v : Vec N) :
    ∑ j, transposeLink f u j * v j = ∑ i, u i * f v i := by
  change dotProductEquiv ℂ (Fin N) ((dotProductEquiv ℂ (Fin N)).symm
    (f.dualMap (dotProductEquiv ℂ (Fin M) u))) v = dotProductEquiv ℂ (Fin M) u (f v)
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem reciprocal {x : Fin (M+1)} {y : Fin (N+1)}
    {a : Fin (N+1)} {b : Fin (M+1)} (ha : a.val+y.val = N) (hb : b.val+x.val = M)
    (h : Attainable K M N (x,y)) : Attainable K N M (a,b) := by
  intro G
  obtain ⟨V,W,hV,hW,hVW⟩ := h (fun j i => transposeLink (G i j))
  refine ⟨fun j => coordinateAnnihilator (W j), fun i => coordinateAnnihilator (V i),
    fun j => ?_,fun i => ?_,fun j i hji => ?_⟩
  · rw [finrank_coordinateAnnihilator,hW j]
    change N - y.val = a.val
    omega
  · rw [finrank_coordinateAnnihilator,hV i]
    change M - x.val = b.val
    omega
  rintro _ ⟨v,hv,rfl⟩
  apply (mem_coordinateAnnihilator_iff _ _).mpr
  intro u hu
  have hh := (mem_coordinateAnnihilator_iff (W j) v).mp hv _
    (hVW i j hji.symm (Submodule.mem_map_of_mem (f:=transposeLink (G i j)) hu))
  rw [show (∑ k, v k * transposeLink (G i j) u k) =
    ∑ k, transposeLink (G i j) u k * v k from Finset.sum_congr rfl fun _ _ => mul_comm _ _,
    transposeLink_pair] at hh
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hh

open Lean in
run_cmd do
  for d in #[``transposeLink_pair,``reciprocal] do
    let extra := (← Lean.collectAxioms d).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{d} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
