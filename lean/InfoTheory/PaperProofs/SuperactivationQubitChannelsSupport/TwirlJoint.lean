import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Twirl
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {X B E : Type} [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq B] [DecidableEq E] {d n : ℕ} [NeZero n]
  (N : Chan X B E) (M : Matrix (X × Twin d) (Fin n) ℂ)

def mixed (n : ℕ) : Op (Fin n) := (n:ℂ)⁻¹ • (1 : Op (Fin n))

lemma mixed_state (n : ℕ) [NeZero n] : IsState (mixed n) := by
  constructor
  · apply PosSemidef.one.smul
    simpa using Complex.zero_le_real.mpr (show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity)
  rw [mixed,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin, smul_eq_mul,
    inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n)]

lemma twisted_entry (x : X) (p : Twin d) (k : Key n) (a : Fin n) :
    twisted M (x,pack k p) a = (n:ℂ)⁻¹ * (M * weyl k) (x,p) a := by
  simp only [twisted, Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,basisMap, Matrix.of_apply,
    pack_eq, ite_and,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [Prod.ext_iff,ite_and,← Finset.ite_sum_zero]

lemma twisted_vanish (x : X) (q : Pair (Slots n d)) (a : Fin n)
    (hq : ∀ k : Key n, ∀ p : Twin d, pack k p ≠ q) : twisted M (x,q) a = 0 := by
  simp [twisted,Matrix.sum_apply,Matrix.mul_apply,basisMap,hq]

lemma average_rows (u v : X × Twin d) (a b : Fin n) :
    (∑ k : Key n, (M * weyl k) u a * conj ((M * weyl k) v b)) =
      (if a = b then (n:ℂ) * ∑ i, M u i * conj (M v i) else 0) := by
  simp only [Matrix.mul_apply, map_sum,map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have he (i j : Fin n) :
      (∑ k : Key n, M u i * weyl k i a * (conj (M v j) * conj (weyl k j b))) =
        M u i * conj (M v j) * (if i = j ∧ a = b then (n:ℂ) else 0) := by
    rw [← weyl_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [show ∀ i, (∑ k : Key n, ∑ j, M u i * weyl k i a * (conj (M v j) * conj (weyl k j b))) =
      ∑ j, M u i * conj (M v j) * (if i = j ∧ a = b then (n:ℂ) else 0) by
        intro i; rw [Finset.sum_comm]; simp_rw [he]]
  by_cases h : a = b <;> simp [h,mul_ite,Finset.mul_sum,mul_comm]

lemma twist_joint :
    jointR (twisted M) = mixed n ⊗ₖ rhoB M := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [jointR,Matrix.of_apply]
  let f : Twin d × Key n → Pair (Slots n d) := fun z => pack z.2 z.1
  have hf : Function.Injective f := by
    rintro ⟨p,k⟩ ⟨q,l⟩ h
    exact Prod.ext (pack_eq.mp h).2 (pack_eq.mp h).1
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [← Fintype.sum_of_injective f hf (fun z => twisted M (x,f z) a * conj (twisted M (y,f z) b))
    (fun q => twisted M (x,q) a * conj (twisted M (y,q) b)) (fun q hq => by
      rw [twisted_vanish M _ q a (fun k p he => hq ⟨(p,k),he⟩),zero_mul]) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [f,twisted_entry,map_mul,map_inv₀,map_natCast]
  rw [kronecker_apply,mixed,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,rhoB,trR,
    Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Complex.star_def]
  simp_rw [mul_mul_mul_comm (n:ℂ)⁻¹ _ (n:ℂ)⁻¹ _,← Finset.mul_sum,average_rows M]
  by_cases h : a = b <;> simp [h,hn,← mul_assoc]


open Lean in
run_cmd do
  for n in #[``mixed, ``mixed_state, ``twisted_entry, ``twisted_vanish, ``average_rows, ``twist_joint] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
