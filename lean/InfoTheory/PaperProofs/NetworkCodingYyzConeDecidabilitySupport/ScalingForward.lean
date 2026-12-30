import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScalingBlocks
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Scaling
variable {V K : ℕ} {N : MultiSourceDAG V K}

private lemma filter_same {X : Type} (S : Finset X) (p : X → Prop) (d e : DecidablePred p) :
    @Finset.filter X p d S = @Finset.filter X p e S := by
  rw [Subsingleton.elim d e]

theorem code_of_block {r ε : ℝ} {t : ℕ} (h : Cert.CodeAt N r ε t) :
    ∃ C : Code N, C.b = 2^t ∧ C.probability ≤ ε ∧
      ∀ i, Fintype.card (C.A i) = Cert.size t r := by
  let M := Cert.size t r
  letI : NeZero M := ⟨(Cert.size_pos t r).ne'⟩
  obtain ⟨f,d,hd,hc,hl,he⟩ := h
  let C : Code N := {
    A := fun _ => Fin M
    fin := fun _ => inferInstance
    add := fun _ => inferInstance
    b := 2^t
    pos := Nat.two_pow_pos t
    send := f
    dead := hd
    causal := hc
    read := d
    locality := hl }
  refine ⟨C,rfl,?_,fun _ => Fintype.card_fin _⟩
  have hk : Fintype.card C.Inputs = M ^ K := by
    change Fintype.card (Fin K → Fin M) = _
    simp
  unfold Code.probability Code.loss
  rw [hk,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine le_trans (le_of_eq ?_) he
  apply congrArg (fun j : ℕ => (j:ℝ) / ((M ^ K : ℕ):ℝ))
  apply congrArg Finset.card
  exact filter_same _ _ _ _

lemma size_upper (t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    logb 2 (Cert.size t r) ≤ t*r := by
  have ht : 0 < (Cert.size t r : ℝ) := by exact_mod_cast Cert.size_pos t r
  rw [logb_le_iff_le_rpow (by norm_num) ht]
  unfold Cert.size
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (Real.one_le_rpow (by norm_num) (by positivity)) (Nat.floor_le (by positivity))

theorem size_limit {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) (hp : ∀ n, 0 < t n)
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => (t n:ℝ)⁻¹ * logb 2 (Cert.size (t n) r)) atTop (𝓝 r) := by
  have h0 : Tendsto (fun n => (t n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have h1 : Tendsto (fun n => r - (t n:ℝ)⁻¹) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x:=r)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds ?_ ?_
  · intro n
    have h : (t n:ℝ)*r - 1 ≤ logb 2 (Cert.size (t n) r) := Cert.size_lower _ _
    have hp' : 0 < (t n:ℝ) := by exact_mod_cast hp n
    rw [le_inv_mul_iff₀ hp',mul_sub,mul_inv_cancel₀ hp'.ne']
    exact h
  · intro n
    have hp' : 0 < (t n:ℝ) := by exact_mod_cast hp n
    exact (inv_mul_le_iff₀ hp').mpr (size_upper _ hr)

theorem achievable_fit {r : ℝ} (h : IsAsympAchievable N r) : Fit N r := by
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have step (n : ℕ) : ∃ t : ℕ, n < t ∧ Cert.CodeAt N r (δ n) t := by
    obtain ⟨L,_,hc⟩ := h.2 (δ n) (by unfold δ; positivity)
    exact ⟨L+n+1,by omega,hc _ (by omega)⟩
  choose t ht hc using step
  choose C hb he hs using fun n => code_of_block (hc n)
  have hp (n) : 0 < t n := Nat.zero_lt_of_lt (ht n)
  have hp' (n) : 0 < (t n:ℝ) := by exact_mod_cast hp n
  have htop : Tendsto t atTop atTop := tendsto_atTop_mono
    (fun n => (ht n).le) tendsto_id
  refine ⟨h.1,C,fun n => (t n:ℝ)⁻¹,fun n => inv_pos.mpr (hp' n),?_,⟨1,le_rfl,?_⟩,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (C n).prob_nonneg) he
  · have hreg (n) : (t n:ℝ)⁻¹ * logb 2 (C n).b = 1 := by
      rw [hb,Nat.cast_pow,Nat.cast_ofNat,logb_pow,logb_self_eq_one (by norm_num),
        mul_one,inv_mul_cancel₀ (hp' n).ne']
    simp_rw [hreg]
    exact tendsto_const_nhds
  · intro i
    refine ⟨r,le_rfl,?_⟩
    simp_rw [hs]
    exact size_limit htop hp h.1

end Scaling

open Lean in
run_cmd do
  for n in #[``Scaling.code_of_block, ``Scaling.size_upper, ``Scaling.size_limit, ``Scaling.achievable_fit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
