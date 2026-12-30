import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Code

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
open Filter
open scoped Topology
variable {L X Y : Type} {d : ℕ} [Fintype L] [Fintype Y]
variable (N : Channel X Y d)

lemma map_sum_get {A : Type} (f : A → ℝ) (l : List A) :
    ∑ i, f (l.get i) = (l.map f).sum := by
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  rfl

theorem code_region (h : CodingLaws N) (n : ℕ) (r : Rate) (ε : ℝ)
    (xs : List (Input (Msg n r) X)) (he : 0 < ε) (he' : ε ≤ 1) (hn : 2 ≤ (n:ℝ)*ε)
    (hc : code N n r ε xs) :
    (cut ε r.1,cut ε r.2) ∈ region N := by
  let p := prior n r
  let q : Wire (Msg n r) := label Prod.snd
  let zs := steps N q xs
  have hl : zs.length = n := (length_steps N q xs).trans hc.1
  haveI : Nonempty (Fin zs.length) := ⟨⟨0,by
    rw [hl]
    by_contra! hz
    have : n = 0 := by omega
    subst n; norm_num at hn⟩⟩
  obtain ⟨hf,hg⟩ := h.fano n r ε xs he he' hc
  obtain ⟨ha,hb,hab⟩ := singleLetter N p (h.entropy _ p) q xs
  have hf' : n*cut ε r.1 ≤ cond p (block (first N) xs) q :=
    (cut_lower he he' hn _).trans hf
  have hg' : n*cut ε r.2 ≤ info p q (block (second N) xs) :=
    (cut_lower he he' hn _).trans hg
  refine collapse N p (h.flag (Fin zs.length) _ p) zs.get _
    (le_max_left _ _) (le_max_left _ _) ?_ ?_ ?_
  · rw [Fintype.card_fin,map_sum_get,hl]
    refine hf'.trans (le_trans ?_ ha)
    exact sub_le_iff_le_add'.mpr ((h.entropy _ p).subadd q _)
  · rw [Fintype.card_fin,map_sum_get,hl]
    exact hg'.trans hb
  rw [Fintype.card_fin,map_sum_get,hl,mul_add]
  exact (add_le_add hf' hg').trans hab

lemma clipped {r : ℝ} (h : 0 ≤ r) :
    Tendsto (fun ε => cut ε r) (𝓝[>] 0) (𝓝 r) := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [cut,sub_zero,one_mul,max_eq_right h] using
    (tendsto_const_nhds (x := (0:ℝ))).max
      (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const r |>.sub ht)

lemma witness {r : Rate} (hr : r ∈ achievable N) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 2 ≤ (n:ℝ)*ε ∧ ∃ xs, code N n r ε xs := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2/ε)
  obtain ⟨n,hkn,hn⟩ := ((eventually_ge_atTop k).and (hr.2.2 ε he)).exists
  exact ⟨n,(div_le_iff₀ he).mp (hk.trans (Nat.cast_le.mpr hkn)),hn⟩

theorem outer (h : CodingLaws N) : capacity N ⊆ closure (region N) := by
  apply closure_minimal _ isClosed_closure
  intro r hr
  apply mem_closure_of_tendsto ((clipped hr.1).prodMk_nhds (clipped hr.2.1))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with ε he he'
  obtain ⟨n,hn,xs,hc⟩ := witness N hr he
  exact code_region N h n r ε xs he he'.le hn hc

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.code_region, ``CQ.outer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
