import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphChannelConverse
open InfoTheory.Bridge InfoTheory.Known.Operational
namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

def unitClamp (x : ℝ) : ℝ := min 1 (max 0 x)
theorem unitClamp_mem (x : ℝ) : unitClamp x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact min_le_left _ _
theorem unitClamp_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : unitClamp x = x := by
  simp [unitClamp, max_eq_right hx.1, min_eq_right hx.2]
theorem unitClamp_mono : Monotone unitClamp := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)
def unitProfile (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := g (unitClamp x) (unitClamp y)
theorem unitProfile_eq (g : ℝ → ℝ → ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    unitProfile g x y = g x y := by simp [unitProfile, unitClamp_eq hx, unitClamp_eq hy]
theorem unitProfile_mono (g : ℝ → ℝ → ℝ)
    (h₁ : ∀ b ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun a => g a b) (Set.Icc 0 1))
    (h₂ : ∀ a ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (g a) (Set.Icc 0 1)) :
    (∀ b, Monotone (fun a => unitProfile g a b)) ∧
      (∀ a, Monotone (unitProfile g a)) := by
  constructor
  · intro b x y h
    exact h₁ _ (unitClamp_mem _) (unitClamp_mem _) (unitClamp_mem _) (unitClamp_mono h)
  · intro a x y h
    exact h₂ _ (unitClamp_mem _) (unitClamp_mem _) (unitClamp_mem _) (unitClamp_mono h)
theorem unitProfile_penalty (g : ℝ → ℝ → ℝ) (c : ℝ) :
    profilePenalty (unitProfile g) c = profilePenalty g c := by
  unfold profilePenalty
  congr 1
  ext v
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨x,hx,y,hy,h⟩ <;> refine ⟨x,hx,y,hy,?_⟩
  · simpa [unitProfile_eq g hx hy] using h
  · simpa [unitProfile_eq g hx hy] using h
theorem log_card_normalized_mem {A : Type*} [Fintype A] (S : Finset A)
    (hS : S.Nonempty) {M : ℕ} (hA : Fintype.card A = M) (hM : 2 ≤ M) :
    log2 (S.card : ℝ) / log2 (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hS1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.one_le_card.mpr hS
  have hSM : (S.card : ℝ) ≤ M := by exact_mod_cast (hA ▸ Finset.card_le_univ S)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hd : 0 < log2 (M : ℝ) := by
    unfold log2
    exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have hlog : log2 (S.card : ℝ) ≤ log2 (M : ℝ) := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hSM) (Real.log_pos (by norm_num)).le
  constructor
  · apply div_nonneg _ hd.le
    unfold log2
    exact div_nonneg (Real.log_nonneg hS1) (Real.log_pos (by norm_num)).le
  · exact (div_le_one hd).mpr hlog

theorem unitProfile_rectangle_eq {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : Finset (U × V)) (S : Finset U) (T : Finset V) (M : ℕ)
    (hU : Fintype.card U = M) (hV : Fintype.card V = M) (hM : 2 ≤ M)
    (hR : (edgeRectangle G S T).Nonempty) (g : ℝ → ℝ → ℝ) :
    unitProfile g (log2 (S.card : ℝ) / log2 (M : ℝ)) (log2 (T.card : ℝ) / log2 (M : ℝ)) =
      g (log2 (S.card : ℝ) / log2 (M : ℝ)) (log2 (T.card : ℝ) / log2 (M : ℝ)) := by
  obtain ⟨⟨u,v⟩, huv⟩ := hR
  have hs : S.Nonempty := ⟨u, (Finset.mem_filter.mp huv).2.1⟩
  have ht : T.Nonempty := ⟨v, (Finset.mem_filter.mp huv).2.2⟩
  exact unitProfile_eq g (log_card_normalized_mem S hs hU hM) (log_card_normalized_mem T ht hV hM)

/-- The printed penalty bounds require monotonicity only inside the square. -/
theorem profilePenalty_bounds_unitSquare (g : ℝ → ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h₁ : ∀ b ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun a => g a b) (Set.Icc 0 1))
    (h₂ : ∀ a ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (g a) (Set.Icc 0 1))
    (h₀ : g 0 0 = 0) : 0 ≤ profilePenalty g c ∧ profilePenalty g c ≤ g 1 1 := by
  have hm := unitProfile_mono g h₁ h₂
  have hz : unitProfile g 0 0 = 0 := by
    rw [unitProfile_eq g ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, h₀]
  simpa only [unitProfile_penalty, unitProfile_eq g ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩] using
    (profilePenalty_bounds hc hm.1 hm.2 hz)

/-- The printed entropy estimate for profiles monotone only on the square. -/
theorem graph_dyadic_entropy_bound_unitSquare {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (G : Finset (U × V)) (μ : ProbDist (U × V))
    (hμ : ∀ z, 0 < μ.pmf z → z ∈ G) (M : ℕ)
    (hU : Fintype.card U = M) (hV : Fintype.card V = M) (hM : 2 ≤ M)
    (g : ℝ → ℝ → ℝ)
    (hg₁ : ∀ b ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun a => g a b) (Set.Icc 0 1))
    (hg₂ : ∀ a ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (g a) (Set.Icc 0 1))
    (hg₀ : g 0 0 = 0) (K c : ℝ) (hK : 0 ≤ K) (hc : c ∈ Set.Icc (1/2 : ℝ) 1)
    (hprofile : ∀ (S : Finset U) (T : Finset V), (edgeRectangle G S T).Nonempty →
      log2 ((edgeRectangle G S T).card : ℝ) ≤
        g (log2 (S.card : ℝ) / log2 (M : ℝ)) (log2 (T.card : ℝ) / log2 (M : ℝ)) *
          log2 (M : ℝ) + K) :
    shannonEntropy μ - c*(shannonEntropy μ.fst + shannonEntropy μ.snd) ≤
      profilePenalty g c * log2 (M : ℝ) + bucketingOverhead M K c := by
  have hm := unitProfile_mono g hg₁ hg₂
  have hz : unitProfile g 0 0 = 0 := by
    rw [unitProfile_eq g ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, hg₀]
  have hp : ∀ (S : Finset U) (T : Finset V), (edgeRectangle G S T).Nonempty →
      log2 ((edgeRectangle G S T).card : ℝ) ≤
        unitProfile g (log2 (S.card : ℝ) / log2 (M : ℝ)) (log2 (T.card : ℝ) / log2 (M : ℝ)) *
          log2 (M : ℝ) + K := by
    intro S T h
    rw [unitProfile_rectangle_eq G S T M hU hV hM h g]
    exact hprofile S T h
  simpa only [unitProfile_penalty] using
    graph_dyadic_entropy_bound G μ hμ M hU hV hM (unitProfile g) hm.1 hm.2 hz K c hK hc hp

/-- The dyadic converse with monotonicity required only on the unit square. -/
theorem graph_dyadic_separation_bound_unitSquare {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (G : Finset (U × V)) (hG : G.Nonempty)
    (M : ℕ) (hU : Fintype.card U = M) (hV : Fintype.card V = M) (hM : 2 ≤ M)
    (g : ℝ → ℝ → ℝ)
    (hg₁ : ∀ b ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun a => g a b) (Set.Icc 0 1))
    (hg₂ : ∀ a ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (g a) (Set.Icc 0 1))
    (hg₀ : g 0 0 = 0) (K : ℝ) (hK : 0 ≤ K)
    (hprofile : ∀ (S : Finset U) (T : Finset V), (edgeRectangle G S T).Nonempty →
      log2 ((edgeRectangle G S T).card : ℝ) ≤
        g (log2 (S.card : ℝ) / log2 (M : ℝ)) (log2 (T.card : ℝ) / log2 (M : ℝ)) *
          log2 (M : ℝ) + K)
    (l : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    let c := (1+l)/2
    let c' := 1/(1+l)
    let D := (1+l)*log2 (G.card : ℝ) - (1+l)*(profilePenalty g c' * log2 (M : ℝ) + bucketingOverhead M K c')
    0 < D → separationRatio (edgeSource G hG) (graphChannel G) ≤
      ((2*c + profilePenalty g c)*log2 (M : ℝ) + bucketingOverhead M K c)/D := by
  have hm := unitProfile_mono g hg₁ hg₂
  have hzero : unitProfile g 0 0 = 0 := by
    rw [unitProfile_eq g ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, hg₀]
  have hp : ∀ (S : Finset U) (T : Finset V), (edgeRectangle G S T).Nonempty →
      log2 ((edgeRectangle G S T).card : ℝ) ≤
        unitProfile g (log2 (S.card : ℝ) / log2 (M : ℝ)) (log2 (T.card : ℝ) / log2 (M : ℝ)) *
          log2 (M : ℝ) + K := by
    intro S T h
    rw [unitProfile_rectangle_eq G S T M hU hV hM h g]
    exact hprofile S T h
  simpa only [unitProfile_penalty] using
    graph_dyadic_separation_bound G hG M hU hV hM (unitProfile g) hm.1 hm.2 hzero K hK hp l hl

run_cmd do
  for result in #[``unitClamp_mem, ``unitClamp_eq, ``unitClamp_mono, ``unitProfile_eq,
      ``unitProfile_mono, ``unitProfile_penalty, ``log_card_normalized_mem, ``unitProfile_rectangle_eq, ``profilePenalty_bounds_unitSquare, ``graph_dyadic_entropy_bound_unitSquare, ``graph_dyadic_separation_bound_unitSquare] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
