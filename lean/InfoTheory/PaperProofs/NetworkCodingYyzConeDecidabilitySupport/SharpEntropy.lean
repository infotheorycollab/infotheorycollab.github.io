import InfoTheory.Known.Entropy
import Mathlib.Data.ZMod.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
open InfoTheory.Bridge
open scoped Classical

abbrev Bits (n : ℕ) := Fin n → ZMod 2

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y]

def H [Nonempty Ω] (f : Ω → X) : ℝ := shannonEntropy (ProbDist.uniform.map f)

def pair (f : Ω → X) (g : Ω → Y) (w : Ω) := (f w, g w)

def Depends (f : Ω → X) (g : Ω → Y) := ∃ d : Y → X, ∀ w, d (g w) = f w

lemma depends_le [Nonempty Ω] {f : Ω → X} {g : Ω → Y} (h : Depends f g) : H f ≤ H g := by
  obtain ⟨d,hd⟩ := h
  have he : d ∘ g = f := funext hd
  have hh := shannonEntropy_map_le d (ProbDist.uniform.map g)
  rw [map_comp_eq,he] at hh
  exact hh

lemma same [Nonempty Ω] {f : Ω → X} {g : Ω → Y}
    (hf : Depends f g) (hg : Depends g f) : H f = H g :=
  le_antisymm (depends_le hf) (depends_le hg)

variable [AddCommGroup Ω] [AddCommGroup X]

lemma uniform (f : Ω → X) (ha : ∀ s t, f (s+t) = f s + f t)
    (hs : Function.Surjective f) :
    ProbDist.uniform.map f = ProbDist.uniform := by
  let P : ProbDist X := ProbDist.uniform.map f
  have hu (a b : X) : P.pmf a = P.pmf b := by
    obtain ⟨v,hv⟩ := hs (b-a)
    unfold P ProbDist.map
    apply Fintype.sum_equiv (Equiv.addRight v)
    intro w
    change (if f w = a then _ else _) = (if f (w+v) = b then _ else _)
    have e : f (w+v) = b ↔ f w = a := by
      rw [ha,hv]
      constructor
      · intro h
        exact add_right_cancel (show f w + (b-a) = a+(b-a) by rw [h,add_comm a,sub_add_cancel])
      · intro h
        rw [h,add_comm,sub_add_cancel]
    simp only [e,ProbDist.uniform]
  have hu' : P.pmf = (ProbDist.uniform : ProbDist X).pmf := by
    funext a
    have he := P.sum_one
    have e : ∑ b : X, P.pmf b = ∑ _ : X, P.pmf a :=
      Finset.sum_congr rfl fun b _ => hu b a
    rw [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
    change _ = 1 / (Fintype.card X : ℝ)
    rw [eq_div_iff (by positivity),mul_comm]
    exact he
  change P = _
  generalize (ProbDist.uniform : ProbDist X) = Q at hu' ⊢
  clear hu
  generalize P = R at hu' ⊢
  cases R
  cases Q
  dsimp only at hu'
  cases hu'
  rfl

theorem full (f : Ω → X) (ha : ∀ s t, f (s+t) = f s + f t)
    (hs : Function.Surjective f) (n : ℕ) (hc : Fintype.card X = 2^n) :
    H f = (n : ℝ) := by
  rw [H,uniform f ha hs,Known.shannonEntropy_uniform,hc,Nat.cast_pow,Nat.cast_ofNat,
    log2,Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

@[simp] lemma card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

lemma indep (α β : Type) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (ProbDist.uniform : ProbDist (α × β)) =
      (ProbDist.uniform : ProbDist α).prod (ProbDist.uniform : ProbDist β) := by
  unfold ProbDist.uniform ProbDist.prod
  congr
  funext x
  simp only [Fintype.card_prod,Nat.cast_mul,one_div,mul_inv_rev,mul_comm]


open Lean in
run_cmd do
  for n in #[``uniform, ``full, ``same, ``indep] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
end
