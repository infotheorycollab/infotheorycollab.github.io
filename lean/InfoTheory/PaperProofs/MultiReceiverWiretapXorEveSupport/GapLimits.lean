import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapModel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap.Limits
open Filter Topology
open scoped Classical

/-- Pointwise estimates on the perturbation family. L denotes log₂ q. -/
structure Estimates (L : ℝ) (c y s : ℝ → ℝ) : Prop where
  pos : 0 < L
  zero : c 0 = L / 2
  upper : ∀ r ∈ Set.Ioo (0:ℝ) 1, c r ≤ L / 4
  lower : ∀ r ∈ Set.Ioo (0:ℝ) 1, (1 - r) / 2 * L + r / 12 ≤ y r
  sandwich : ∀ r ∈ Set.Ioo (0:ℝ) 1, y r ≤ s r
  factor : ∀ r ∈ Set.Ioo (0:ℝ) 1, s r ≤ 2 * c r

variable {L : ℝ} {c y s : ℝ → ℝ}

lemma positive (h : Estimates L c y s) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    0 < s r ∧ 0 < c r := by
  have hp : 0 < (1 - r) / 2 * L + r / 12 := by
    have := h.pos
    have := sub_pos.mpr hr.2
    have := hr.1
    positivity
  have hs := hp.trans_le ((h.lower r hr).trans (h.sandwich r hr))
  exact ⟨hs,by linarith [h.factor r hr]⟩

theorem ceg_limit (h : Estimates L c y s) :
    Tendsto c (𝓝[>] 0) (𝓝 (L / 4)) := by
  have hl : Tendsto (fun r : ℝ => (1 - r) / 4 * L + r / 24) (𝓝[>] 0) (𝓝 (L / 4)) := by
    have hc : Continuous (fun r : ℝ => (1 - r) / 4 * L + r / 24) := by fun_prop
    convert (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto using 1; ring_nf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr
    linarith [h.lower r hr, h.sandwich r hr, h.factor r hr]
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr using h.upper r hr

theorem additive_gap (h : Estimates L c y s) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    (1 - 2 * r) / 4 * L + r / 12 ≤ y r - c r := by
  linarith [h.lower r hr,h.upper r hr]

theorem gap_diverges {C Y S : ℕ → ℝ → ℝ}
    (h : ∀ q : ℕ, 2 ≤ q → Estimates (log2 q) (C q) (Y q) (S q))
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) (1/2)) :
    Tendsto (fun q => Y q r - C q r) atTop atTop := by
  have ht : Tendsto (fun q : ℕ => log2 q) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop
    (show 0 < (1 - 2 * r) / 4 by linarith [hr.2]))
  filter_upwards [eventually_ge_atTop 2] with q hq
  have ha := additive_gap (h q hq) (r := r) ⟨hr.1,by linarith [hr.2]⟩
  linarith [hr.1]

def ratios {W : Type*} (C Y S : W → ℝ) :=
  {a : ℝ | ∃ w, 0 < S w ∧ a = Y w / C w}

theorem ratio_sup {W : Type*} (C Y S : W → ℝ)
    (hy : ∀ w, 0 < S w → Y w ≤ S w) (hf : ∀ w, 0 < S w → S w ≤ 2 * C w)
    (w : ℝ → W) (h : Estimates L (C ∘ w) (Y ∘ w) (S ∘ w)) :
    sSup (ratios C Y S) = 2 := by
  have hb : ∀ a ∈ ratios C Y S, a ≤ 2 := by
    rintro _ ⟨v,hv,rfl⟩
    exact (div_le_iff₀ (by linarith [hf v hv] : 0 < C v)).mpr ((hy v hv).trans (hf v hv))
  have he : (ratios C Y S).Nonempty :=
    ⟨_,w (1/2), (positive h (r := 1/2) (by constructor <;> norm_num)).1,rfl⟩
  apply le_antisymm (csSup_le he hb)
  have hl : Tendsto (fun r : ℝ => 2 * (1-r)) (𝓝[>] 0) (𝓝 2) := by
    have hc : Continuous (fun r : ℝ => 2 * (1-r)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr
  obtain ⟨hs,hc⟩ := positive h hr
  refine le_trans ?_ (le_csSup (s := ratios C Y S) ⟨2,hb⟩ ⟨w r,hs,rfl⟩)
  apply (le_div_iff₀ hc).mpr
  have hu := mul_le_mul_of_nonneg_left (h.upper r hr)
    (show 0 ≤ 2 * (1-r) by linarith [hr.2])
  change _ ≤ (Y ∘ w) r
  linarith [h.lower r hr,hr.1]

theorem both_ratios {W : Type*} (C Y S : W → ℝ)
    (hy : ∀ w, 0 < S w → Y w ≤ S w) (hf : ∀ w, 0 < S w → S w ≤ 2 * C w)
    (w : ℝ → W) (h : Estimates L (C ∘ w) (Y ∘ w) (S ∘ w)) :
    sSup (ratios C Y S) = 2 ∧ sSup (ratios C S S) = 2 := by
  refine ⟨ratio_sup C Y S hy hf w h,ratio_sup C S S (fun _ _ => le_rfl) hf w (L := L) ?_⟩
  exact ⟨h.pos,h.zero,h.upper,fun r hr => (h.lower r hr).trans (h.sandwich r hr),
    fun _ _ => le_rfl,h.factor⟩

variable {q : ℕ}

def path (hq : 2 ≤ q) (r : ℝ) : DMC (Letter q) (Alphabet q) :=
  if hr : r ∈ Set.Icc (0:ℝ) 1 then eve hq r hr else eve hq 0 (by constructor <;> norm_num)

lemma path_eq (hq : 2 ≤ q) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    path hq r = eve hq r hr := by simp [path,hr]

/-- The topology of entrywise convergence on the channel simplex. -/
local instance channelTopology : TopologicalSpace (DMC (Letter q) (Alphabet q)) :=
  TopologicalSpace.induced DMC.trans inferInstance

lemma tendsto_path (hq : 2 ≤ q) : Tendsto (path hq) (𝓝[>] 0) (𝓝 (path hq 0)) := by
  rw [nhds_induced,tendsto_comap_iff]
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro z
  have hr := (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  rw [path_eq hq 0 hz]
  cases z with
  | inl a =>
    refine ((tendsto_const_nhds (x := (1:ℝ)) |>.sub hr).mul
      (tendsto_const_nhds (x := ((tags (1/2) (by constructor <;> norm_num)
        (reveal (@Prod.fst (Fin q) (Fin q))) (reveal Prod.snd)).trans x a)))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r h
    simp only [Function.comp_apply,path_eq hq r ⟨h.1.le,h.2.le⟩]
    rfl
  | inr b =>
    refine (hr.mul (tendsto_const_nhds (x := ((tags (1/6) (by constructor <;> norm_num)
      (reveal id) (pairChan (size hq))).trans x b)))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r h
    simp only [Function.comp_apply,path_eq hq r ⟨h.1.le,h.2.le⟩]
    rfl

theorem discontinuous (hq : 2 ≤ q)
    (h : Estimates L (CEG (reveal Prod.fst) (reveal Prod.snd) ∘ path hq) y s) :
    ¬ ContinuousAt (CEG (reveal Prod.fst) (reveal Prod.snd)) (path hq 0) := by
  intro hc
  have hh := tendsto_nhds_unique (ceg_limit h) (hc.tendsto.comp (tendsto_path hq))
  have hz := h.zero
  simp only [Function.comp_apply] at hz
  linarith [h.pos]

def restricted {W : Type*} (C Y S : W → ℝ) (admissible : W → Prop) :=
  {a : ℝ | ∃ w, admissible w ∧ 0 < S w ∧ a = Y w / C w}

/-- The approximation oracle may choose a different noise level for
every rational perturbation and tolerance. No uniform modulus is needed. -/
theorem rational_sup {W : Type*} (C Y S : W → ℝ) (admissible : W → Prop)
    (hy : ∀ w, admissible w → Y w ≤ S w)
    (hf : ∀ w, admissible w → S w ≤ 2 * C w)
    (hw : ∀ ε : ℚ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ → ∃ w, admissible w ∧
      C w ≤ 1/4 + δ ∧ (1 - (ε:ℝ))/2 + (ε:ℝ)/12 - δ ≤ Y w) :
    sSup (restricted C Y S admissible) = 2 := by
  have hb : ∀ a ∈ restricted C Y S admissible, a ≤ 2 := by
    rintro _ ⟨v,hv,hs,rfl⟩
    exact (div_le_iff₀ (by linarith [hf v hv] : 0 < C v)).mpr ((hy v hv).trans (hf v hv))
  have ha (r : ℝ) (hr : r < 2) : ∃ a ∈ restricted C Y S admissible, r < a := by
    obtain ⟨ε,hε,hε'⟩ := exists_rat_btwn
      (show (0:ℝ) < min (1/8) ((2-r)/32) by
        exact lt_min (by norm_num) (by linarith))
    obtain ⟨hu,hl⟩ := lt_min_iff.mp hε'
    have hu' : (ε:ℝ) < 1 := by linarith
    obtain ⟨w,hw',hc,hy'⟩ := hw ε (by exact_mod_cast hε) (by exact_mod_cast hu') ε hε
    have hs := hy w hw'
    have hf' := hf w hw'
    have hh : 1/8 < C w := by linarith
    refine ⟨_,⟨w,hw',by linarith,rfl⟩,(lt_div_iff₀ (by linarith : 0 < C w)).mpr ?_⟩
    linarith [mul_lt_mul_of_pos_left hh (sub_pos.mpr hr)]
  obtain ⟨a,ha',_⟩ := ha 0 (by norm_num)
  refine le_antisymm (csSup_le ⟨a,ha'⟩ hb) ?_
  by_contra! h
  obtain ⟨z,hz,hl⟩ := ha _ h
  exact hl.not_ge (le_csSup ⟨2,hb⟩ hz)

theorem rational_ratios {W : Type*} (C Y S : W → ℝ) (admissible : W → Prop)
    (hy : ∀ w, admissible w → Y w ≤ S w)
    (hf : ∀ w, admissible w → S w ≤ 2 * C w)
    (hw : ∀ ε : ℚ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ → ∃ w, admissible w ∧
      C w ≤ 1/4 + δ ∧ (1 - (ε:ℝ))/2 + (ε:ℝ)/12 - δ ≤ Y w) :
    sSup (restricted C Y S admissible) = 2 ∧ sSup (restricted C S S admissible) = 2 := by
  refine ⟨rational_sup C Y S admissible hy hf hw, rational_sup C S S admissible
    (fun _ _ => le_rfl) hf ?_⟩
  intro ε hlo hhi δ hδ
  obtain ⟨w,ha,hc,hl⟩ := hw ε hlo hhi δ hδ
  exact ⟨w,ha,hc,hl.trans (hy w ha)⟩

open Lean in
run_cmd do
  for n in #[``positive, ``ceg_limit, ``additive_gap, ``gap_diverges, ``ratio_sup, ``both_ratios, ``path_eq, ``tendsto_path, ``discontinuous, ``rational_sup, ``rational_ratios] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap.Limits
end
