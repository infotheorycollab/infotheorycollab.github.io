import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedCount
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedLower

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {m N : ℕ} {X : Type} (A : BitSubspace m) (e : X ≃ A)

def encode (x : Fin N → X) (i : Fin N) : BitVector m := (e (x i)).1

lemma translate_count {p : ℝ} {L : ℕ} {C : Finset (Fin N → X)}
    (hl : listBound C (encode A e) p L) :
    (C.card:ℝ) * ((ball (Fin N) (weight A) (N*(p*m))).card:ℝ) ≤
      (Fintype.card A:ℝ)^N * L := by
  let f := fun (v : Fin N → A) (i : Fin N) => (v i).1
  have hd : ((Finset.univ : Finset (Fin N → A)).card:ℝ) = (Fintype.card A:ℝ)^N := by
    simp
  rw [← hd]
  apply count_hits hl Finset.univ f
  intro x _
  let u := fun i => e (x i)
  apply inject_hits (fun v => u-v) (fun v w h => sub_right_inj.mp h)
  intro v hv
  have h := (Finset.mem_filter.mp hv).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  simpa [distance,encode,f,u,weight,cost] using h

lemma log_count {C L q : ℕ} {a : ℝ} (hc : 0 < C) (hl : 0 < L) (hq : 0 < q)
    (h : (C:ℝ) * (exp a / 2) ≤ (q:ℝ)^N * L) :
    log C + a - log 2 ≤ N * log q + log L := by
  have hh := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) (by norm_num),
    log_exp,log_mul (by positivity) (by positivity),log_pow] at hh
  linarith

theorem fixed_converse (hm : 0 < m) {p : ℝ} (hp : 0 < p)
    {C : (N : ℕ) → Finset (Fin N → X)} {L : ℕ → ℕ}
    (hc : ∀ N, 0 < (C N).card) (hl : ∀ N, 0 < L N)
    (hlb : ∀ N, listBound (C N) (encode A e) p (L N))
    (hs : Tendsto (fun N => log (L N) / (N:ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, rate m N (C N).card ≤ capacity A p + ε := by
  intro ε hε
  have := ln2
  let δ := ε*(m*log 2)/3
  have hd : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun N : ℕ => log 2 / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [zero_lower A hm hp hd,hs.eventually (gt_mem_nhds hd),
    ht.eventually (gt_mem_nhds hd),eventually_gt_atTop 0] with N hb h1 h2 hN
  have hn : 0 < (N:ℝ) := by positivity
  have hh := log_count (hc N) (hl N) (Fintype.card_pos (α:=A))
    ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (C N).card)).trans
      (translate_count A e (hlb N)))
  rw [rate,div_le_iff₀ (by positivity)]
  have h3 := (div_lt_iff₀ hn).mp h1
  have h4 := (div_lt_iff₀ hn).mp h2
  unfold δ at *
  linarith


open Lean in
run_cmd do
  for n in #[``translate_count, ``log_count, ``fixed_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
