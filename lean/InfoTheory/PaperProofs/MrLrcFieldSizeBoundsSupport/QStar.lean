import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Existence
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Prop1MdsEquiv
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm3AsymptoticsAndDuality
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm7ExactSmallBounds

/- Attainment and minimum-field-size forms of Theorems 2, 3 and 5. -/
namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

theorem thm2a_double_cs_asymp_qStar_unconditional {h : ℕ} (hh : 3 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g r a : ℕ), 2 ≤ g → 1 ≤ a → a + h ≤ r →
      c * (g : ℝ) ^ ((1 : ℝ) / (2 * ((h - 1 : ℕ) : ℝ))) *
        ((r - a : ℕ) : ℝ) ^ (1 + ((min a (h - 2) : ℕ) : ℝ) / ((h - 1 : ℕ) : ℝ)) ≤ (qStar g r h a : ℝ) := by
  rcases thm2a_double_cs_asymp hh with ⟨c₀, hc₀, hb⟩
  exact ⟨c₀, hc₀, fun g r a hg ha hr => hb g r a _ hg ha hr (existsMRLRC_qStar g r h a)⟩

theorem thm2b_quotient_opt_asymp_qStar {a h : ℕ} (ha : 1 ≤ a) (hha : a + 3 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g r : ℕ), 2 ≤ g → a + h ≤ r →
      c * ((g - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((a + 2 : ℕ) : ℝ)) *
        (r : ℝ) ^ (2 - (2 : ℝ) / ((a + 2 : ℕ) : ℝ)) ≤ (qStar g r h a : ℝ) := by
  rcases thm2b_quotient_opt_asymp ha hha with ⟨c₀, hc₀, hb⟩
  exact ⟨c₀, hc₀, fun g r hg hr => hb g r _ hg hr (existsMRLRC_qStar g r h a)⟩

theorem thm2b_quotient_opt_uniform_r43_qStar {h : ℕ} (hh : 4 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g r a : ℕ), 2 ≤ g → 1 ≤ a → a + 3 ≤ h → a + h ≤ r →
       c * (r : ℝ) ^ ((4 : ℝ) / 3) ≤ (qStar g r h a : ℝ) := by
  rcases thm2b_quotient_opt_uniform_r43 hh with ⟨c₀, hc₀, hb⟩
  exact ⟨c₀, hc₀, fun g r a hg ha hah hr => hb g r a _ hg ha hah hr (existsMRLRC_qStar g r h a)⟩

theorem thm3a_cor_3r_4_1_asymp_qStar :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ), 4 ≤ r →
      c * (r : ℝ) ^ ((3 : ℝ) / 2) ≤ (qStar 3 r 4 1 : ℝ) := by
  rcases thm3a_cor_3r_4_1_asymp with ⟨c₀, hc₀, hb⟩
  exact ⟨c₀, hc₀, fun r hr => hb _ r hr (existsMRLRC_qStar 3 r 4 1)⟩

theorem thm3b_g3_bound_asymp_qStar {a h : ℕ} (ha : 1 ≤ a) (hh : 4 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ), a + h ≤ r →
      c * (r : ℝ) ^ (2 - (1 : ℝ) / ((min (a + 1) (h - 1) : ℕ) : ℝ)) ≤ (qStar 3 r h a : ℝ) := by
  rcases thm3b_g3_bound_asymp ha hh with ⟨c₀, hc₀, hb⟩
  exact ⟨c₀, hc₀, fun r hr => hb _ r hr (existsMRLRC_qStar 3 r h a)⟩

theorem thm3c_g2_uniform_asymp_qStar {h : ℕ} (hh : 3 ≤ h) :
    ∃ c_h : ℝ, 0 < c_h ∧ ∀ (r a : ℕ), 1 ≤ a → a + h < r →
      let c := min a (r - a - h)
      let m := min c (h - 2)
      c_h * (r : ℝ) ^ (1 + max ((m : ℝ) / ((h - 1 : ℕ) : ℝ)) ((m : ℝ) / ((m + 2 : ℕ) : ℝ))) ≤ (qStar 2 r h a : ℝ) ∧
      c_h * (r : ℝ) ^ ((4 : ℝ) / 3) ≤ (qStar 2 r h a : ℝ) := by
  rcases thm3c_g2_uniform_asymp hh with ⟨c₀, hc₀, hb⟩
  exact ⟨c₀, hc₀, fun r a ha hr => hb _ r a ha hr (existsMRLRC_qStar 2 r h a)⟩

theorem thm3a_qStar_ge_unconditional {g r h a t : ℕ}
    (hg : 2 ≤ g) (hh : 2 ≤ h) (ha : 1 ≤ a) (har : a < r)
    (ht1 : t ≤ r - a) (ht2 : t ≤ h - 1)
    (hcond : h - t ≤ (g - 1) * (r - a)) :
    qStar (g - 1) r (h - t) a ≤ qStar g r h a :=
  thm3a_qStar_ge hg hh ha har ht1 ht2 hcond ⟨_, existsMRLRC_qStar g r h a⟩

theorem thm3d_complete_dichotomy_qStar (hH2 : GGY20_H2_UpperBound)
    (hGGY : GGY20_Thm1_1) {g h a : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h) (ha : 1 ≤ a) :
    (h ≤ 2 → ∃ (c₁ c₂ : ℝ) (r₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ r : ℕ, r₀ ≤ r →
      c₁ * ((g * r : ℕ) : ℝ) ≤ (qStar g r h a : ℝ) ∧
      (qStar g r h a : ℝ) ≤ c₂ * ((g * r : ℕ) : ℝ)) ∧
    (3 ≤ h → 0 < epsDichotomy g h a ∧
      ∃ (c : ℝ) (r₀ : ℕ), 0 < c ∧ ∀ (r : ℕ), r₀ ≤ r →
        c * ((g * r : ℕ) : ℝ) ^ (1 + epsDichotomy g h a) ≤ (qStar g r h a : ℝ)) := by
  obtain ⟨small, large⟩ := thm3d_complete_dichotomy hH2 hGGY hg hh ha
  refine ⟨small, fun h3 => ?_⟩
  obtain ⟨he, c, r₀, hc, hb⟩ := large h3
  exact ⟨he, c, r₀, hc, fun r hr => hb _ r hr (existsMRLRC_qStar g r h a)⟩

theorem thm5a_doubled_linear_lb_qStar {g r : ℕ}
    (hg : 2 ≤ g) (hr : 3 ≤ r) (hne : ¬ (g = 2 ∧ r = 3)) :
    (g - 2) * Nat.choose r 2 + 3 * r - 6 ≤ qStar g r 3 1 := by
  obtain ⟨F, hF, hFin, hcard, L, G, hMR⟩ := existsMRLRC_qStar g r 3 1
  rw [← hcard]
  exact thm5a_doubled_linear_lb hg hr hne hMR

theorem thm5a_r4_lb_qStar {g : ℕ} (hg : 2 ≤ g) :
    6 * g - 5 ≤ qStar g 4 3 1 :=
  thm5a_r4_lb hg (existsMRLRC_qStar g 4 3 1)

theorem thm5b_r3_mrlrc_lb_qStar {g : ℕ} (hg : 3 ≤ g) :
    3 * g - 2 ≤ qStar g 3 3 1 :=
  thm5b_r3_mrlrc_lb hg (existsMRLRC_qStar g 3 3 1)

-- Theorem 3(a) also prints the MDS variant. Add a group, force local MDS,
-- then drop the added group with t = 0. No second polynomial construction.
theorem exists_mrlrc_mds_of_two_le_h {g r h a : ℕ}
    (hg : 1 ≤ g) (hh : 2 ≤ h) (ha : 1 ≤ a) (har : a < r)
    (hcond : h ≤ g * (r - a)) : ∃ q, ExistsMRLRC_MDS q g r h a := by
  obtain ⟨F, hF, hFin, hc, L, G, hm⟩ := existsMRLRC_qStar (g + 1) r h a
  have hmds := prop1a_local_mds_forcing (g := g+1) (h := h) (by omega) har ha (by omega) (by simpa using hcond) hm
  have hex : ExistsMRLRC_MDS (Fintype.card F) (g + 1) r h a :=
    ⟨F, hF, hFin, rfl, L, G, hm, hmds⟩
  exact ⟨_, thm3a_group_dropping_mds (g := g+1) (t := 0) (by omega) hh ha har
    (Nat.zero_le _) (Nat.zero_le _) (by simpa using hcond) hex⟩

theorem thm3a_qStarMDS_ge {g r h a t : ℕ}
    (hg : 2 ≤ g) (hh : 2 ≤ h) (ha : 1 ≤ a) (har : a < r)
    (ht1 : t ≤ r - a) (ht2 : t ≤ h - 1)
    (hcond : h - t ≤ (g - 1) * (r - a)) :
    qStarMDS (g - 1) r (h - t) a ≤ qStarMDS g r h a := by
  have hfeas : h ≤ g * (r - a) := by
    calc
      h ≤ (g - 1) * (r - a) + (r - a) := by omega
      _ = g * (r - a) := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ g)]
  exact le_qStarMDS_of_forall (exists_mrlrc_mds_of_two_le_h (by omega) hh ha har hfeas)
    fun _ hex => qStarMDS_le_of_exists (thm3a_group_dropping_mds hg hh ha har ht1 ht2 hcond hex)

/-- One more global row in a larger code also handles the case h = 1.
It is removed along with the last group. -/
theorem existsMRLRC_MDS_qStarMDS {g r h a : ℕ}
    (hg : 1 ≤ g) (hh : 1 ≤ h) (ha : 1 ≤ a) (har : a < r)
    (hcond : h ≤ g * (r - a)) : ExistsMRLRC_MDS (qStarMDS g r h a) g r h a := by
  have hfeas : h + 1 ≤ (g + 1) * (r - a) := by rw [Nat.add_one_mul]; omega
  obtain ⟨q, hq⟩ := exists_mrlrc_mds_of_two_le_h (g := g + 1) (h := h + 1)
    (by omega) (by omega) ha har hfeas
  apply Nat.sInf_mem (s := {q | ExistsMRLRC_MDS q g r h a})
  exact ⟨q, thm3a_group_dropping_mds (g := g + 1) (h := h + 1) (t := 1)
    (by omega) (by omega) ha har (by omega) (by omega) (by simpa using hcond) hq⟩

theorem thm3a_cor_chain_qStar :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 4 ≤ r →
      c * (r : ℝ) ^ ((3 : ℝ) / 2) ≤ (qStar 2 r 3 1 : ℝ) ∧
      qStar 2 r 3 1 ≤ qStar 3 r 4 1 := by
  obtain ⟨c, hc, hb⟩ := thm3a_cor_2r_3_1_asymp
  refine ⟨c, hc, fun r hr => ⟨hb _ r hr (existsMRLRC_qStar 2 r 3 1), ?_⟩⟩
  exact thm3a_qStar_ge_unconditional (g := 3) (h := 4) (t := 1) (r := r) (a := 1)
    (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)

theorem thm7_analytic_lower_bounds_qStar :
    7 ≤ qStar 3 3 3 1 ∧ 11 ≤ qStar 4 3 3 1 ∧ 7 ≤ qStar 2 4 3 1 ∧
    13 ≤ qStar 5 3 3 1 ∧ 9 ≤ qStar 2 5 3 1 := by
  obtain ⟨_, h₁, h₂, h₃, h₄, h₅⟩ := thm7_analytic_lower_bounds
  exact ⟨h₁ _ (existsMRLRC_qStar _ _ _ _), h₂ _ (existsMRLRC_qStar _ _ _ _),
    h₃ _ (existsMRLRC_qStar _ _ _ _), h₄ _ (existsMRLRC_qStar _ _ _ _),
    h₅ _ (existsMRLRC_qStar _ _ _ _)⟩

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
