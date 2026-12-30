import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Free
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Averages

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype V] [Fintype W]
  {v : V} {S T : Finset V}

scoped instance hashFinite : Fintype (V →ₗ[ZMod 2] W) :=
  Fintype.ofInjective (fun L : V →ₗ[ZMod 2] W => (L : V → W)) DFunLike.coe_injective

def hashSet (v : V) (w : W) := univ.filter fun L : V →ₗ[ZMod 2] W => L v = w

def conditioned (hv : v ≠ 0) (w : W) : Law (V →ₗ[ZMod 2] W) :=
  .uniform (hashSet v w) (by
    obtain ⟨L,hL⟩ := atZero hv w
    exact ⟨L,mem_filter.mpr ⟨mem_univ _,hL⟩⟩)

lemma condition_congr (hv : v ≠ 0) (w : W) {F G : (V →ₗ[ZMod 2] W) → ℝ}
    (h : ∀ L : V →ₗ[ZMod 2] W, L v = w → F L = G L) :
    (conditioned hv w).avg F = (conditioned hv w).avg G := by
  simp only [conditioned,Law.uniform]
  rw [sum_congr (s₂ := hashSet v w) rfl (fun L hL => h L (mem_filter.mp hL).2)]

lemma condition_translate (hv : v ≠ 0) (w : W) (F : (V →ₗ[ZMod 2] W) → ℝ)
    {G : V →ₗ[ZMod 2] W} (hg : G v = 0) :
    (conditioned hv w).avg (fun H => F (H+G)) = (conditioned hv w).avg F := by
  simp only [conditioned,Law.uniform]
  congr 1
  refine sum_bij (fun H _ => H+G) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro H hH
    simp [hashSet,hg,(mem_filter.mp hH).2]
  · intro H _ L _ e; exact add_right_cancel e
  · intro H hH
    exact ⟨H-G,by simp [hashSet,hg,(mem_filter.mp hH).2],sub_add_cancel _ _⟩

def uniformLaw (α : Type) [Fintype α] [Nonempty α] : Law α :=
  Law.uniform univ univ_nonempty

lemma uniformLaw_eq {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniformLaw α).avg f = (∑ x, f x) / Fintype.card α := by
  simp [uniformLaw,Law.uniform]

lemma freeFactor (hv : v ≠ 0) (w : W) {x : V} (h : FreeAt v (insert x S))
    (hx : x ∉ S) (f : W → ℝ) (g : (V → W) → ℝ)
    (hg : ∀ H L, (∀ u ∈ S, H u = L u) → g H = g L) :
    (conditioned hv w).avg (fun H => f (H x) * g H) =
      (uniformLaw W).avg f * (conditioned hv w).avg (fun H => g H) := by
  let P := conditioned hv w
  have hne := h.ne (mem_insert_self x S)
  have hshift (a : W) : P.avg (fun H => f (H x + a) * g H) =
      P.avg (fun H => f (H x) * g H) := by
    obtain ⟨G,hG⟩ := (h.independent hv).extend (fun y => if y = x then a else 0)
    have h0 : G v = 0 := by rw [hG v (by simp),if_neg hne.symm]
    have h1 : G x = a := by rw [hG x (by simp),if_pos rfl]
    refine Eq.trans ?_ (condition_translate hv w (fun H => f (H x) * g H) h0)
    refine P.congr (fun H => ?_)
    rw [LinearMap.add_apply,h1]
    congr 1
    apply hg
    intro u hu
    have hu' : u ≠ x := by rintro rfl; contradiction
    rw [LinearMap.add_apply,hG u (by simp [hu]),if_neg hu',add_zero]
  have he (H : V →ₗ[ZMod 2] W) : (∑ a : W, f (H x + a) * g H) =
      (∑ a : W, f a) * g H := by
    rw [← sum_mul]
    exact congrArg (· * g H) (Fintype.sum_equiv (Equiv.addLeft (H x)) _ f (fun _ => rfl))
  have e := P.sum univ (fun H a => f (H x + a) * g H)
  simp only [he,hshift,P.scale,sum_const,card_univ,nsmul_eq_mul] at e
  rw [uniformLaw_eq,div_mul_eq_mul_div]
  exact (eq_div_iff (by positivity : (Fintype.card W : ℝ) ≠ 0)).mpr (by
    change P.avg _ * _ = _ * P.avg _
    rw [mul_comm]; exact e.symm)

open Lean in
run_cmd do
  for nm in #[``condition_congr, ``condition_translate, ``uniformLaw_eq, ``freeFactor] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
