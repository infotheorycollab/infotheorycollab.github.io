import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Copies
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BinaryNat
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]

/-- Devetak--Winter, Proc. R. Soc. A 461 (2005), Theorem 3.4
(arXiv:quant-ph/0306078, Theorem 13). Single-Kraus instruments suffice.
The unnormalized conditional entropy already includes the outcome probability. -/
def OneWay (ρ : Op (A × B)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ (r : ℕ) (K : Fin r → Op (Fin n → A)),
    (∑ i, (K i)ᴴ * K i) = 1 ∧ 0 < ∑ i, conditional (alice (K i) (copies ρ n))

def Postselect (ρ : Op (A × B)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ K : Op (Fin n → A), 0 < conditional (alice K (copies ρ n))

lemma oneWay_select {ρ : Op (A × B)} (h : OneWay ρ) : Postselect ρ := by
  obtain ⟨n,hn,r,K,_,he⟩ := h
  refine ⟨n,hn,?_⟩
  by_contra! hh
  exact he.not_ge (Finset.sum_nonpos (fun i _ => hh (K i)))

lemma cond_smul {ρ : Op (A × B)} (h : ρ.PosSemidef) {p : ℝ} (hp : 0 ≤ p) :
    conditional ((p:ℂ) • ρ) = p * conditional ρ := by
  have hs : trL ρ = ∑ a, ρ.submatrix (fun b => (a,b)) (fun b => (a,b)) := by
    ext i j; simp [trL,Matrix.sum_apply]
  have ht : (trL ρ).PosSemidef := by
    rw [hs]; exact posSemidef_sum _ fun a _ => h.submatrix _
  have he : trL ((p:ℂ) • ρ) = (p:ℂ) • trL ρ := by
    ext i j; simp [trL,Finset.mul_sum]
  rw [conditional,he,S_smul ht hp,S_smul h hp,trace_trL,conditional]
  ring

lemma alice_smul (ρ : Op (A × B)) (K : Op A) (c : ℝ) :
    alice ((c:ℂ) • K) ρ = ((↑(c*c):ℂ)) • alice K ρ := by
  simp only [alice,smul_kronecker,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]

lemma unit_bound (K : Op A) :
    ∃ c : ℝ, 0 < c ∧ ((1 : Op A) - ((c:ℂ) • K)ᴴ * ((c:ℂ) • K)).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self K
  let U : Op A := h.isHermitian.eigenvectorUnitary
  let d := h.isHermitian.eigenvalues
  let a := 1 + ∑ i, d i
  have hd (i : A) : 0 ≤ d i := h.eigenvalues_nonneg _
  have ha : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hd i)
  have hl (i : A) : d i ≤ a := le_trans
    (Finset.single_le_sum (f:=d) (fun j _ => hd j) (Finset.mem_univ i)) (by unfold a; linarith)
  let c := (Real.sqrt a)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have he : c*c = a⁻¹ := by unfold c; rw [← mul_inv,Real.mul_self_sqrt ha.le]
  have hz : (Matrix.diagonal fun i => ((1 - a⁻¹ * d i : ℝ):ℂ)).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ ((1 - a⁻¹ * d i : ℝ):ℂ)
    rw [Complex.zero_le_real,sub_nonneg]
    exact (inv_mul_le_iff₀ ha).mpr (by simpa using hl i)
  refine ⟨c,hc,?_⟩
  have hr : Kᴴ * K = U * Matrix.diagonal (fun i => (d i:ℂ)) * Uᴴ := spectral_decomp_mat h.isHermitian
  have hu : U * Uᴴ = 1 := eigenvectorUnitary_mul_right h.isHermitian
  have he' : (Matrix.diagonal fun i => ((1 - a⁻¹ * d i : ℝ):ℂ)) =
      (1 : Op A) - ((a⁻¹ : ℝ):ℂ) • Matrix.diagonal (fun i => (d i:ℂ)) := by
    ext i j; by_cases hi : i=j <;> simp [hi,Matrix.one_apply,Matrix.diagonal_apply]
  have hh := hz.mul_mul_conjTranspose_same U
  rw [he',Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hu,Matrix.mul_smul,Matrix.smul_mul] at hh
  simpa only [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,he,hr] using hh


open Lean in
run_cmd do
  for n in #[``OneWay, ``Postselect, ``oneWay_select, ``cond_smul, ``alice_smul, ``unit_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
