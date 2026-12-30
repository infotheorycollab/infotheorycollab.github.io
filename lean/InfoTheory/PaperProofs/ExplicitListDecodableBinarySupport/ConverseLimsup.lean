import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseLimit
import Mathlib.Data.EReal.Operations

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {s : ℕ} (D : ℕ → Instance s)

lemma list_nonneg (d : Instance s) : 0 ≤ listRate d := by
  have := ln2
  exact div_nonneg (Finset.sum_nonneg (fun j _ => log_nonneg (by exact_mod_cast d.P.hell j)))
    (by positivity)

theorem depth_converse {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Growth D)
    (M : ℕ → ℕ) (hm : ∀ n, 0 < M n) (hc : ∀ n, represents (D n) p (M n)) :
    limsup (fun n => (bitRate (D n) (M n):EReal)) atTop ≤
      (depth p s:EReal) + limsup (fun n => (listRate (D n):EReal)) atTop := by
  let l := limsup (fun n => (listRate (D n):EReal)) atTop
  change _ ≤ _ + l
  by_cases ht : l = ⊤
  · simp [ht]
  have hb : l ≠ ⊥ := by
    intro he
    have hz : l < ((0:ℝ):EReal) := by simp [he]
    obtain ⟨n,hn⟩ := (eventually_lt_of_limsup_lt hz (by isBoundedDefault)).exists
    exact (EReal.coe_lt_coe_iff.mp hn).not_ge (list_nonneg _)
  rw [← EReal.coe_toReal ht hb,← EReal.coe_add]
  by_contra! hh
  obtain ⟨b,hb₁,hb₂⟩ := EReal.exists_between_coe_real hh
  have hw := EReal.coe_lt_coe_iff.mp hb₁
  let η := (b-(depth p s+l.toReal))/3
  have he : 0 < η := by unfold η; linarith
  have hl : l < ((l.toReal+η : ℝ):EReal) :=
    (EReal.le_coe_toReal ht).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  apply hb₂.not_ge
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventual_converse D hp h he,
    eventually_lt_of_limsup_lt hl (by isBoundedDefault)] with n hn hx
  apply EReal.coe_le_coe_iff.mpr
  have hi := EReal.coe_lt_coe_iff.mp hx
  have hu := hn _ (hm n) (hc n)
  unfold η at *
  linarith

lemma small_local (h : Growth D)
    (hs : ∀ j : Fin s, Tendsto (fun n => log ((D n).P.ell j) / (D n).m) atTop (𝓝 0)) :
    Tendsto (fun n => listRate (D n)) atTop (𝓝 0) := by
  have hh := (tendsto_finsetSum Finset.univ (fun i _ => hs i)).div_const (log 2)
  simpa [listRate,← Finset.sum_div,div_div] using hh

theorem small_converse {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Growth D)
    (hs : ∀ j : Fin s, Tendsto (fun n => log ((D n).P.ell j) / (D n).m) atTop (𝓝 0))
    (M : ℕ → ℕ) (hm : ∀ n, 0 < M n) (hc : ∀ n, represents (D n) p (M n)) :
    limsup (fun n => bitRate (D n) (M n)) atTop ≤ depth p s := by
  refine le_of_forall_pos_le_add fun η hη => limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (x:=0) ?_) ?_
  · intro n
    have := ln2
    exact div_nonneg (log_nonneg (by exact_mod_cast hm n)) (by unfold lengthNat; positivity)
  filter_upwards [eventual_converse D hp h (half_pos hη),
    (small_local D h hs).eventually (gt_mem_nhds (half_pos hη))] with n hn hl
  linarith [hn _ (hm n) (hc n)]


open Lean in
run_cmd do
  for n in #[``list_nonneg, ``depth_converse, ``small_local, ``small_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
