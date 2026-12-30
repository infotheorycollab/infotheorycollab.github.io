import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedBarrier
import Mathlib.Data.EReal.Basic

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {N m : ℕ}

def permute (σ : Equiv.Perm (Fin N × Fin m)) (x : Fin N → BitVector m)
    (i : Fin N) (k : Fin m) := x (σ (i,k)).1 (σ (i,k)).2

lemma permute_distance (σ : Equiv.Perm (Fin N × Fin m)) (x y : Fin N → BitVector m) :
    distance (permute σ x) (permute σ y) = distance x y := by
  let f (i : Fin N × Fin m) := (bitWt1 (x i.1 i.2 - y i.1 i.2):ℝ)
  simpa [distance,bitWeight,permute,f,Fintype.sum_prod_type] using Equiv.sum_comp σ f

lemma permute_inverse (σ : Equiv.Perm (Fin N × Fin m)) (x : Fin N → BitVector m) :
    permute σ.symm (permute σ x) = x := by
  funext i k
  let f (u : Fin N × Fin m) := x u.1 u.2
  exact congrArg f (σ.apply_symm_apply (i,k))

def Concat.outer (D : Concat N) := log D.C.card / (N*log D.q)

lemma Concat.unpermute (D : Concat N) {p : ℝ} {L : ℕ}
    (σ : Equiv.Perm (Fin N × Fin D.m)) (hl : listBound D.C (permute σ) p L) :
    D.listed p L := by
  intro y
  simpa [permute_distance] using hl (permute σ y)

lemma Concat.factor (D : Concat N) (ho : 0 < D.outer) :
    D.binary / D.outer = D.inner := by
  unfold Concat.outer at ho ⊢
  have hn : (N:ℝ) ≠ 0 := by intro e; simp [e] at ho
  have hc : log D.C.card ≠ 0 := by intro e; simp [e] at ho
  unfold Concat.binary rate Concat.inner
  field_simp

theorem threshold_liminf (D : ∀ N, Concat N) {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) (1/2)) {L : ℕ → ℕ} (hL : ∀ N, 0 < L N)
    (hl : ∀ N, (D N).listed p (L N))
    (hc : Tendsto (fun N => (D N).binary) atTop (𝓝 (c p)))
    (hs : Tendsto (fun N => (D N).listRate (L N)) atTop (𝓝 0)) :
    (threshold p : EReal) ≤ liminf (fun N => ((D N).inner : EReal)) atTop := by
  by_contra! hh
  obtain ⟨r,h₁,h₂⟩ := EReal.exists_between_coe_real hh
  apply h₁.not_ge
  apply le_liminf_of_le
  · isBoundedDefault
  filter_upwards [threshold_necessary D hp hL hl hc hs r (EReal.coe_lt_coe_iff.mp h₂)]
    with N hN
  exact EReal.coe_le_coe_iff.mpr hN.le

/-- A high-rate outer code cannot succeed by flattening binary inner blocks.
An arbitrary edge permutation is allowed at each length. -/
theorem flattening (D : ∀ N, Concat N) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (σ : ∀ N, Equiv.Perm (Fin N × Fin (D N).m))
    (ho : Tendsto (fun N => (D N).outer) atTop (𝓝 1))
    {L : ℕ → ℕ} (hL : ∀ N, 0 < L N)
    (hl : ∀ N, listBound (D N).C (permute (σ N)) p (L N))
    (hs : Tendsto (fun N => (D N).listRate (L N)) atTop (𝓝 0)) :
    ¬ Tendsto (fun N => (D N).binary) atTop (𝓝 (c p)) := by
  intro hc
  have ht : Tendsto (fun N => (D N).inner) atTop (𝓝 (c p)) := by
    have h := hc.div ho one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [ho.eventually (lt_mem_nhds zero_lt_one)] with N hN
    exact (D N).factor hN
  obtain ⟨r,h₁,h₂⟩ := exists_between (threshold_gap hp)
  have hh := threshold_necessary D hp hL (fun N => (D N).unpermute _ (hl N)) hc hs r h₂
  obtain ⟨_,hu,hv⟩ := (hh.and (ht.eventually (gt_mem_nhds h₁))).exists
  exact hu.not_ge hv.le


open Lean in
run_cmd do
  for n in #[``permute_distance, ``permute_inverse, ``Concat.unpermute, ``Concat.factor, ``threshold_liminf, ``flattening] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
