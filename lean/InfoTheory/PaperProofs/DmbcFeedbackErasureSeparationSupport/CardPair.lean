import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardPosterior

/-! Two-receiver cut polytope, conditional sufficient statistics and common parts. -/
namespace InfoTheory.PaperProofs.Dmbc.Pair
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {Z X U : Type} [Fintype Z] [Fintype X] [Fintype U]
  {Y : Bool → Type} [∀ i, Fintype (Y i)] (μ : ProbDist (Z × X))
  (f : ∀ i, X → Y i) (B : Bool → ℝ) (c : ℝ)

def cuts (J : ℝ) : Set (Bool → ℝ) :=
  {R | (∀ i, 0 ≤ R i) ∧ (∀ i, R i ≤ B i + c) ∧
    R false + R true ≤ B false + B true + c + J}

def rect : Set (Bool → ℝ) := {R | (∀ i, 0 ≤ R i) ∧ ∀ i, R i ≤ B i + c}

def gain := sumCap (region B c (tuples μ f)) - (B false + B true + c)

theorem poly_pair {b R : Bool → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hr : ∀ i, 0 ≤ R i) (hi : ∀ i, R i ≤ d + b i)
    (hs : R false + R true ≤ d + (b false + b true)) : R ∈ poly b d := by
  refine (Dmbc.split hd hr).mpr ⟨fun i => max 0 (R i - b i),fun _ => le_max_left _ _,?_,?_⟩
  · rw [Fintype.sum_bool]
    rcases le_total 0 (R true - b true) with ht|ht <;>
      rcases le_total 0 (R false - b false) with hf|hf <;>
      simp [max_eq_left,max_eq_right,ht,hf] <;> linarith [hi false,hi true]
  · intro i
    linarith [le_max_right (0:ℝ) (R i - b i)]

theorem outer (hf : Recover f) :
    region B c (tuples μ f) ⊆ cuts B c (J μ f) := by
  rintro R ⟨a,ha,hr,hR⟩
  obtain ⟨hi,hj⟩ := pair_bounds μ f hf ha
  refine ⟨hR.1,fun i => ?_,?_⟩
  · have h := hR.2 {i} (singleton_nonempty i)
    simp at h
    linarith [(hi i).2]
  · have h := hR.2 univ univ_nonempty
    simp [T] at h hj
    linarith

theorem gain_opt (hf : Recover f) (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c) :
    IsGreatest (T '' {a ∈ tuples μ f | a.1 ≤ c}) (gain μ f B c) := by
  obtain ⟨a,ha,hr,hm,he⟩ := sumCap_region hB hc (isCompact_tuples μ f) (tuples_zero μ f)
    (fun a h i => ((pair_bounds μ f hf h).1 i).1)
  have e : gain μ f B c = T a := by rw [gain,he,Fintype.sum_bool,T]; ring
  rw [e]
  exact hm

theorem gain_upper (hf : Recover f) (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c) :
    gain μ f B c ≤ min c (J μ f) := by
  obtain ⟨a,⟨ha,hr⟩,he⟩ := (gain_opt μ f B c hf hB hc).1
  obtain ⟨hi,hj⟩ := pair_bounds μ f hf ha
  rw [← he]
  refine le_min ?_ hj
  simp [T]
  linarith [(hi false).2,(hi true).2]

theorem gain_nonneg (hf : Recover f) (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c) :
    0 ≤ gain μ f B c :=
  (gain_opt μ f B c hf hB hc).2 ⟨0,⟨tuples_zero μ f,hc⟩,by simp [T]⟩
variable [∀ i, Nonempty (Y i)]

def best := min (t μ f false) (t μ f true)

theorem bounds (hf : Recover f) :
    J μ f ≤ best μ f ∧ best μ f ≤ max (t μ f false) (t μ f true) ∧
    max (t μ f false) (t μ f true) ≤ max (entropy μ f false) (entropy μ f true) :=
  ⟨le_min (endpt_bounds μ f hf false).1 (endpt_bounds μ f hf true).1,
    (min_le_left _ _).trans (le_max_left _ _),
    max_le_max (endpt_bounds μ f hf false).2 (endpt_bounds μ f hf true).2⟩

theorem optimal_stat (hf : Recover f) :
    ∃ a ∈ tuples μ f, a.1 = best μ f ∧ T a = J μ f := by
  rcases le_total (t μ f false) (t μ f true) with h|h
  · exact ⟨_,endpt_mem μ f hf false,(min_eq_left h).symm,by simp [T,endpt]⟩
  · exact ⟨_,endpt_mem μ f hf true,(min_eq_right h).symm,by simp [T,endpt]⟩

theorem sandwich (hf : Recover f) (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c) (hj : 0 < J μ f) :
    J μ f * min 1 (c / best μ f) ≤ gain μ f B c ∧ gain μ f B c ≤ min c (J μ f) := by
  refine ⟨?_,gain_upper μ f B c hf hB hc⟩
  obtain ⟨a,ha,he,ht⟩ := optimal_stat μ f hf
  have hp := hj.trans_le (bounds μ f hf).1
  let l := min 1 (c / best μ f)
  have hl : 0 ≤ l := le_min zero_le_one (div_nonneg hc hp.le)
  have hle : l * best μ f ≤ c := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine (gain_opt μ f B c hf hB hc).2 ⟨l • a,⟨scale_tuple _ _ ha hl (min_le_left _ _),?_⟩,?_⟩
  · change l * a.1 ≤ c
    rw [he]
    exact hle
  · change T (l • a) = J μ f * l
    rw [← ht]
    simp [T]
    ring

theorem saturation (hf : Recover f) (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c)
    (ht : best μ f ≤ c) :
    sumCap (region B c (tuples μ f)) = B false + B true + c + J μ f := by
  obtain ⟨a,ha,he,ht'⟩ := optimal_stat μ f hf
  have h := (gain_opt μ f B c hf hB hc).2 ⟨a,⟨ha,he.trans_le ht⟩,ht'⟩
  have h' := (gain_upper μ f B c hf hB hc).trans (min_le_right _ _)
  unfold gain at *
  linarith

theorem full_cuts (hf : Recover f) (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c)
    (ht : max (t μ f false) (t μ f true) ≤ c) :
    region B c (tuples μ f) = cuts B c (J μ f) := by
  have hu (i : Bool) : t μ f i ≤ c := by
    cases i
    · exact (max_le_iff.mp ht).1
    · exact (max_le_iff.mp ht).2
  have hj := (gain_nonneg μ f B c hf hB hc).trans
    ((gain_upper μ f B c hf hB hc).trans (min_le_right _ _))
  have hjc := (bounds μ f hf).1.trans ((bounds μ f hf).2.1.trans ht)
  let E (i b : Bool) := B b + if b = i then c else J μ f
  have hE (i) : E i ∈ region B c (tuples μ f) := by
    refine ⟨_,endpt_mem μ f hf i,hu i,poly_pair (sub_nonneg.mpr (hu i)) ?_ ?_ ?_⟩
    · intro b
      exact add_nonneg (hB b) (by split <;> assumption)
    · intro b
      simp only [E,Pi.add_apply,endpt]
      split <;> linarith [hu i]
    · cases i <;> simp [E,endpt] <;> linarith
  refine Set.Subset.antisymm (outer μ f B c hf) ?_
  rintro R ⟨hR,hi,hs⟩
  let v := max (J μ f) (R false - B false)
  have hv : v ≤ c := max_le hjc (by linarith [hi false])
  have hv' : J μ f ≤ v := le_max_left _ _
  obtain ⟨l,hl,hl',he⟩ : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ l * (c - J μ f) = v - J μ f := by
    rcases hjc.eq_or_lt with e|e
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    · have h := sub_pos.mpr e
      exact ⟨_,div_nonneg (sub_nonneg.mpr hv') h.le,(div_le_one h).mpr (by linarith),
        div_mul_cancel₀ _ h.ne'⟩
  let W := l • E false + (1-l) • E true
  have hw : W ∈ region B c (tuples μ f) := convex_region (convex_tuples μ f)
    (hE false) (hE true) hl (sub_nonneg.mpr hl') (by ring)
  have hle (i) : R i ≤ W i := by
    cases i
    · simp [W,E]
      have hr : R false - B false ≤ v := le_max_right _ _
      linarith
    · simp [W,E]
      have hr : v ≤ B true + c + J μ f - R true :=
        max_le (by linarith [hi true]) (by linarith)
      linarith
  obtain ⟨a,ha,hr,hW⟩ := hw
  exact ⟨a,ha,hr,hR,fun S hS => (sum_le_sum fun i _ => hle i).trans (hW.2 S hS)⟩

open Lean in
run_cmd do
  for decl in [``bounds, ``sandwich, ``saturation, ``full_cuts] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Pair
