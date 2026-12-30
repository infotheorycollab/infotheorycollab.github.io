import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedConcat
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedExponent

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {N : ℕ}

lemma normalized {m j : ℕ} {p δ r s t : ℝ} (hm : 0 < m) (hn : 0 < N) (hj : j ≤ N)
    (hd : 0 ≤ δ)
    (hlog : r + (j:ℝ)*m*(log 2*h p-δ) - log 2 ≤
      j*(m*log 2) + ((N:ℝ)-j)*s + t) :
    r / (N*(m*log 2)) - t / (N*(m*log 2)) ≤
      (1-(j:ℝ)/N)*(s/(m*log 2)) + ((j:ℝ)/N)*c p + δ/log 2 + 1/(N:ℝ) := by
  have := ln2
  have h₁ := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ N by exact_mod_cast hj)
    (by positivity : 0 ≤ (m:ℝ)*δ)
  have h₂ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m by exact_mod_cast hm) ln2.le
  unfold c
  field_simp
  linarith

lemma finite_rates (D : Concat N) {p x δ B : ℝ} {L : ℕ} (hL : 0 < L)
    (hl : D.listed p L) (hd : 0 ≤ δ)
    (hv : ∀ (I : Type) [Fintype I], B ≤ (Fintype.card I : ℝ) →
      ∀ t : ℝ, (Fintype.card I : ℝ)*x ≤ t →
      exp ((Fintype.card I : ℝ)*(log 2*h x-δ))/2 ≤ ((ball I bit t).card : ℝ))
    {j : ℕ} (hn : 0 < N) (hj : j ≤ N) (hb : B ≤ (j:ℝ)) (hx : (j:ℝ)*x ≤ N*p) :
    D.binary - D.listRate L ≤
      (1-(j:ℝ)/N)*D.inner + ((j:ℝ)/N)*c x + δ/log 2 + 1/(N:ℝ) :=
  normalized D.hm hn hj hd (window_log D hL hl hv hj
    (hb.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast D.hm))) hx)

lemma floor_large {β : ℝ} (hb : 0 < β) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, B ≤ (⌊β*(N:ℝ)⌋₊:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((B+1)/β))] with N hN
  have h := (div_le_iff₀ hb).mp hN
  linarith [Nat.lt_floor_add_one (β*(N:ℝ))]

lemma window_asymptotic (D : ∀ N, Concat N) {p x β : ℝ}
    (hx : x ∈ Ioc (0:ℝ) (1/2)) (hb : β ∈ Ioc (0:ℝ) 1) (he : β*x = p)
    (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (D N).inner ≤ s → ∀ L, 0 < L → (D N).listed p L →
      (D N).binary - (D N).listRate L ≤ (1-β)*s + β*c x + ε := by
  have := ln2
  let δ := (ε/2)*log 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,_,hv⟩ := binary_volume hx hd
  let j (N : ℕ) := ⌊β*(N:ℝ)⌋₊
  have ht : Tendsto (fun N : ℕ => (1-(j N:ℝ)/N)*s + ((j N:ℝ)/N)*c x +
      δ/log 2 + 1/(N:ℝ)) atTop (𝓝 ((1-β)*s + β*c x + δ/log 2 + 0)) :=
    ((((tendsto_const_nhds.sub (floor_limit hb.1.le)).mul_const s).add
      ((floor_limit hb.1.le).mul_const (c x))).add_const (δ/log 2)).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hu : (1-β)*s + β*c x + δ/log 2 + 0 < (1-β)*s + β*c x + ε := by
    rw [show δ/log 2 = ε/2 from mul_div_cancel_right₀ _ ln2.ne']; linarith
  filter_upwards [floor_large hb.1 B,ht.eventually (gt_mem_nhds hu),
    eventually_gt_atTop 0] with N hN hh hn
  intro hr L hL hl
  have hj : j N ≤ N := floor_bound hb.1.le hb.2 N
  have he' : (j N:ℝ)*x ≤ N*p := by
    rw [← he]
    have ht' := mul_le_mul_of_nonneg_right
      (Nat.floor_le (mul_nonneg hb.1.le (Nat.cast_nonneg N))) hx.1.le
    exact ht'.trans_eq (by ring)
  have hp : 0 ≤ 1-(j N:ℝ)/N :=
    sub_nonneg.mpr ((div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast hj))
  refine (finite_rates (D N) hL hl hd.le hv hn hj hN he').trans (le_trans ?_ hh.le)
  gcongr


open Lean in
run_cmd do
  for n in #[``normalized, ``finite_rates, ``floor_large, ``window_asymptotic] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
