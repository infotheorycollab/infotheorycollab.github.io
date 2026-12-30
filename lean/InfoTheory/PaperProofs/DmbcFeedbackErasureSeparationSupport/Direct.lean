import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectStreams
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputePipe

/-! Operational direct coding theorem. All sufficiently large blocklengths are
covered with exactly the requested message counts, including zero-rate users. -/
open InfoTheory.Bridge Finset Filter
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {I X Z Y U : Type} [Fintype I] [Fintype Z] [Fintype U] [Fintype X] [Fintype Y]
  {Xp Yp Zp : I → Type} [∀ i, Fintype (Zp i)] [∀ i, Fintype (Xp i)] [∀ i, Fintype (Yp i)]
  (μ : ProbDist (Bundle Z Zp)) (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)

theorem strict_kernel (hu : Uniformizable φ ψ μ)
    (K : Z → Msg Zp → U → ℝ) (hK : Valid K)
    {fb : Bool} {R Rs Rp : I → ℝ} {Rd : ℝ}
    (hR : ∀ i, 0 ≤ R i) (hs : ∀ i, 0 ≤ Rs i) (hp : ∀ i, 0 ≤ Rp i) (hd : 0 ≤ Rd)
    (hm : ∀ i, R i = 0 ∨ R i < Rs i + Rp i)
    (hp' : ∀ i, Rp i = 0 ∨ Rp i < baseline μ i + (gains μ proj K).2 i)
    (hc : Rd + ∑ i, Rs i = 0 ∨ Rd + ∑ i, Rs i < common μ)
    (hj : (fb = true ∧ (gains μ proj K).1 < Rd) ∨ Subsingleton U) :
    achievable φ ψ μ fb R := by
  have : Nonempty X := inhabited_of_law hu.1.choose
  have : ∀ i, Nonempty (Xp i) := fun i => inhabited_of_law (hu.2 i).choose
  have : ∀ i, Nonempty (Zp i) := fun i => inhabited_of_law (μ.map fun z => z.2 i)
  obtain ⟨L,hL⟩ := blocks hm
  obtain ⟨ε,he,hj',hp''⟩ : ∃ ε : ℝ, 0 < ε ∧
      ((fb = true ∧ (gains μ proj K).1 + ε < Rd) ∨ Subsingleton U) ∧
      ∀ i, Rp i = 0 ∨ Rp i + ε < baseline μ i + (gains μ proj K).2 i := by
    rcases hj with ⟨hfb,hr⟩|ht
    · obtain ⟨ε,h₁,h₂,h₃⟩ := slack (sub_pos.mpr hr) hp'
      exact ⟨ε,h₁,Or.inl ⟨hfb,by linarith⟩,h₃⟩
    · obtain ⟨ε,h₁,_,h₃⟩ := slack zero_lt_one hp'
      exact ⟨ε,h₁,Or.inr ht,h₃⟩
  refine ⟨hR,?_⟩
  intro η hη
  let c := ((L:ℝ)+1)*(Fintype.card I + 1)
  have hcp : 0 < c := by unfold c; positivity
  let δ := η / c
  have hδ : 0 < δ := div_pos hη hcp
  have hn : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (L+1)*n ≤ N → N ≤ (L+1)*(n+1) →
      ∃ (e : Enc (fun i => Fin (count N (R i))) (Bundle Z Zp) (Bundle X Xp) N)
        (d : Dec (fun i => Fin (count N (R i))) Y Yp N),
        Causal fb e ∧ error φ ψ μ e d ≤ η := by
    filter_upwards [common_pipe μ φ hu.1 hc hδ,
      description_exists μ K hK he (half_pos hδ) hj',
      eventually_all.mpr (fun i => private_pipe μ ψ K hK i (hu.2 i) (hp'' i) hδ),
      eventually_all.mpr (fun i => split_message L (hR i) (hL i))]
      with n hcom hdesc hpriv hemb N hlow hhigh
    obtain ⟨J,d,hJ,ht⟩ := hdesc
    have nz (k : ℕ) (r : ℝ) : Nonempty (Fin (count k r)) := ⟨⟨0,count_one k r⟩⟩
    letI : ∀ i, Nonempty (Fin (count N (R i))) := fun i => nz _ _
    letI : ∀ i, Nonempty (Fin (count n (Rs i))) := fun i => nz _ _
    letI : ∀ i, Nonempty (Fin (count n (Rp i))) := fun i => nz _ _
    letI : Nonempty (Fin (count n Rd)) := nz _ _
    have eq : η = ((L:ℝ)+1)*(Fintype.card I+1)*δ := (mul_div_cancel₀ η hcp.ne').symm
    rw [eq]
    exact assemble (M := fun i => Fin (count N (R i))) (S := fun i => Fin (count n (Rs i)))
      (P := fun i => Fin (count n (Rp i))) (Rp := Rp) (Rc := Rd + ∑ i, Rs i)
      μ φ ψ J hJ hcom (fun i => hpriv i J d ht) hlow
      (fun i => Classical.choice (hemb i N hhigh))
      (by simpa using combined n hs hd) (fun i => by simpa using count_le n (hp i)) hδ.le
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hn
  refine ⟨(L+1)*n₀, fun N hN => ?_⟩
  have hl : 0 < L+1 := by omega
  apply hn₀ (N/(L+1)) ((Nat.le_div_iff_mul_le hl).mpr (by rwa [mul_comm]))
    N (Nat.mul_div_le _ _)
  rw [Nat.mul_add, Nat.mul_one]
  exact le_of_lt (by have := Nat.mod_add_div N (L+1); have := Nat.mod_lt N hl; omega)

theorem direct_coding (hu : Uniformizable φ ψ μ) : DirectCoding φ ψ μ := by
  intro fb a R Rs Rp hR hs hp hm hp' hc
  rcases hc with ⟨hfb,⟨U,inst,K,hK,rfl⟩,hr⟩|⟨rfl,h⟩
  · obtain ⟨Rd,h₁,h₂⟩ := exists_between (lt_sub_iff_add_lt.mpr hr)
    exact strict_kernel μ φ ψ hu K hK hR hs hp ((gains_nonneg μ proj K hK).trans h₁.le)
      hm hp' (Or.inr (lt_sub_iff_add_lt.mp h₂)) (Or.inl ⟨hfb,h₁⟩)
  · let K : Z → Msg Zp → Unit → ℝ := fun _ _ _ => 1
    have hK : Valid K := fun _ _ => ⟨fun _ => zero_le_one,by simp [K]⟩
    have hz : gains μ proj K = 0 := by simp [K,gains,base,residual]
    apply strict_kernel μ φ ψ hu K hK hR hs hp (le_refl 0) hm _ _ (Or.inr inferInstance)
    · rwa [hz]
    · rcases h with h|h
      · exact Or.inr (by simpa using h)
      · exact Or.inl (by simp [h])

open Lean in
run_cmd do
  for decl in [``direct_coding, ``strict_kernel] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Direct
