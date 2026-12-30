import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupGadgetCosets
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupLimit

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace Gadget
variable {n : ℕ} [NeZero n] {g u : Space n} {ε : ℝ} {D : ℕ}
    {w : Label n → ℕ} {R : ℝ}

lemma pack_rates (S : Scheme n) {K : ℝ} (hk : 0 < K) (hR : 0 ≤ R)
    (hs : ∀ A, R * w (src A) < K * bits (S.X (src A)))
    (ht : ∀ j, K * bits (S.X (sig j)) ≤ w (sig j)) :
    ∀ᶠ t : ℕ in atTop, Nonempty (Code n w t (IC.count t R)) := by
  have hl : ∀ᶠ t : ℕ in atTop, ∀ A, (t:ℝ)*(R*w (src A)) ≤
      (⌊(t:ℝ)*K⌋₊ : ℝ)*bits (S.X (src A)) :=
    eventually_all.mpr fun A => IC.many hk (IC.bits_nonneg _) (hs A)
  filter_upwards [hl] with t hh
  letI : NeZero (IC.count t R) := ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)).ne'⟩
  apply S.pack (k:=⌊(t:ℝ)*K⌋₊)
  · intro A
    exact (mul_le_mul_of_nonneg_left (IC.bits_count t hR) (Nat.cast_nonneg _)).trans
      (by linarith only [hh A])
  intro j
  linarith only [mul_le_mul_of_nonneg_right
    (Nat.floor_le (show 0 ≤ (t:ℝ)*K by positivity)) (IC.bits_nonneg (S.X (sig j))),
    mul_le_mul_of_nonneg_left (ht j) (Nat.cast_nonneg t)]

lemma cost_error (he : ∀ A, |u A - g A| ≤ ε) (he0 : 0 ≤ ε) (j : Sig n) :
    cost u j ≤ cost g j + 2*ε := by
  have hu (A) := (abs_le.mp (he A)).2
  have hl (A) := (abs_le.mp (he A)).1
  cases j with
  | v i => unfold cost;linarith [hu {i}]
  | w p => unfold cost;linarith [hu p.val.1.val]
  | e A => unfold cost;linarith [hu univ,hl A.val.val]
  | prime p => unfold cost;linarith [hu univ,hl p.val.1.val]
  | helper p => unfold cost;linarith [hu (insert p.val.2 p.val.1.val),hl {p.val.2}]

lemma cost_limit {T : ℕ → Cosets n} {a : ℕ → ℝ}
    (ht : ∀ A, Tendsto (fun k => a k * (T k).rank A) atTop (𝓝 (u A))) (j : Sig n) :
    Tendsto (fun k => a k * cost (T k).rank j) atTop (𝓝 (cost u j)) := by
  cases j <;> simp only [cost,mul_sub] <;> first | exact ht _ | exact (ht _).sub (ht _)

/-- The universal factor follows only from two-coordinate capacities.
The choice of a strictly larger dilation gives slack for integer packing. -/
theorem achieve (d : Density n) (hu : InAlmostEntropicCone n u)
    (he : ∀ A, |u A - g A| ≤ ε) (he0 : 0 ≤ ε)
    (hg : ∀ l, 1 ≤ weight g l) (hD : 0 < D) (hw : ∀ l, (w l : ℝ) = D * weight g l)
    (hR : 0 ≤ R) (hr : R < (1-ε)/(1+2*ε)) :
    ∀ᶠ t : ℕ in atTop, Nonempty (Code n w t (IC.count t R)) := by
  have hr' := (lt_div_iff₀ (show 0 < 1+2*ε by positivity)).mp hr
  let δ := (1-ε-R*(1+2*ε))/(R+1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hδ' : δ*(R+1) = 1-ε-R*(1+2*ε) := div_mul_cancel₀ _ (by positivity)
  let b := 1+2*ε+δ
  have hb : 0 < b := by unfold b; positivity
  have hb' : R*b < 1-ε := by unfold b;linarith
  obtain ⟨T,a,hp,_,ht⟩ := d u hu
  have hs : ∀ᶠ k in atTop, ∀ A : Part n, R*b*g A.val < a k * (T k).rank A.val := by
    apply eventually_all.mpr
    intro A
    apply (ht _).eventually
    apply Ioi_mem_nhds
    have h : 1 ≤ g A.val := hg (src A)
    nlinarith only [(abs_le.mp (he A.val)).1,mul_lt_mul_of_pos_right hb'
      (zero_lt_one.trans_le h),mul_le_mul_of_nonneg_left h he0]
  have ht' : ∀ᶠ k in atTop, ∀ j, a k * cost (T k).rank j < b * cost g j := by
    apply eventually_all.mpr
    intro j
    apply (cost_limit ht j).eventually_lt_const
    have h : 1 ≤ cost g j := hg (sig j)
    unfold b
    nlinarith only [cost_error he he0 j,mul_le_mul_of_nonneg_left h he0,
      mul_pos hδ (zero_lt_one.trans_le h)]
  obtain ⟨k,h1,h2⟩ := (hs.and ht').exists
  have ha := hp k
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  apply pack_rates (Concrete.scheme (T k)) (K:=a k * D / b) (by positivity) hR
  · intro A
    rw [hw,Concrete.scheme_weight,div_mul_eq_mul_div,lt_div_iff₀ hb]
    change R * ((D:ℝ) * g A.val) * b < a k * D * (T k).rank A.val
    linarith only [mul_lt_mul_of_pos_left (h1 A) hd]
  intro j
  rw [hw,Concrete.scheme_weight,div_mul_eq_mul_div,div_le_iff₀ hb]
  change a k * D * cost (T k).rank j ≤ (D:ℝ) * cost g j * b
  linarith only [mul_lt_mul_of_pos_left (h2 j) hd]

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.achieve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
