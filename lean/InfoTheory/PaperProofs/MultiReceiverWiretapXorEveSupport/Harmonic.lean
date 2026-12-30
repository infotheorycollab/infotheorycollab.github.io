import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.TimeShare

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
open Finset InfoTheory.Bridge
variable {A B X Y T Z : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype T] [Fintype Z]

variable (W : DMC X Y) (V : DMC X T) (E : DMC X Z)

theorem score_le_CEG [Nonempty Y] (p : Aux X) (h : penalty E p = 0) :
    CEGScore W V E p ≤ CEG W V E := by
  refine le_csSup ⟨log2 (Fintype.card Y), ?_⟩ ⟨p,h,rfl⟩
  rintro _ ⟨q,_,rfl⟩
  exact (min_le_left _ _).trans
    ((sub_le_self _ (condMutualInfo_nonneg _)).trans (info_bound _))

theorem ceg_le_yag [Nonempty Y] (p : Aux X) (hp : penalty E p = 0) :
    CEG W V E ≤ YAG W V E := by
  refine csSup_le ⟨_,p,hp,rfl⟩ ?_
  rintro _ ⟨q,hq,rfl⟩
  refine le_trans ?_ (score_le_YAG W V E q)
  unfold YAGScore
  rw [hq]
  apply le_min le_rfl
  unfold CEGScore
  exact min_le_iff.mpr (by rcases le_total (info₁ W q - info₁ E q) (info₂ V q - info₂ E q)
                           with h|h
                           · left; linarith
                           · right; linarith)

def coin (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : ProbDist Bool :=
  ⟨fun b => if b then t else 1-t, fun b => by cases b; exact sub_nonneg.mpr hu; exact ht,
    by simp⟩

theorem time_share [Nonempty Y] (a : A) (b : B) (R : ProbDist (A × X)) (S : ProbDist (B × X))
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    min (t * prefixScore W E R) ((1-t) * prefixScore V E S) ≤ CEG W V E ∧
      CEG W V E ≤ YAG W V E := by
  let Q := coin t ht hu
  have h := feasible_zero E _ (share_feasible a b Q R S)
  refine ⟨?_, ceg_le_yag W V E _ h⟩
  have g := score_le_CEG W V E _ h
  simpa only [CEGScore,share_left,share_right,Q,coin, Bool.false_eq_true,↓reduceIte,
    prefixScore,mul_sub] using g

theorem harmonic_two [Nonempty Y] (a : A) (b : B) (R : ProbDist (A × X)) (S : ProbDist (B × X))
    (hr : 0 ≤ prefixScore W E R) (hs : 0 ≤ prefixScore V E S) :
    prefixScore W E R * prefixScore V E S / (prefixScore W E R + prefixScore V E S) ≤
      CEG W V E ∧ CEG W V E ≤ YAG W V E := by
  by_cases h : 0 < prefixScore W E R + prefixScore V E S
  · have le : prefixScore V E S / (prefixScore W E R + prefixScore V E S) ≤ 1 :=
      (div_le_one h).mpr (le_add_of_nonneg_left hr)
    obtain ⟨g,k⟩ := time_share W V E a b R S _ (div_nonneg hs h.le) le
    refine ⟨le_trans (le_min ?_ ?_) g, k⟩ <;> apply le_of_eq <;> field_simp; ring
  have g := time_share W V E a b R S 0 le_rfl zero_le_one
  have r : prefixScore W E R = 0 := by linarith
  have s : prefixScore V E S = 0 := by linarith
  simpa [s,r] using g

theorem harmonic_ratio {c d s r : ℝ} (hs : 0 < s) (hu : s ≤ min c d)
    (hr : c*d/(c+d) ≤ r) :
    s/r ≤ 1 + min c d / max c d ∧ 1 + min c d / max c d ≤ 2 := by
  have hc := hs.trans_le (hu.trans (min_le_left _ _))
  have hd := hs.trans_le (hu.trans (min_le_right _ _))
  have hl : 0 < c*d/(c+d) := by positivity
  constructor
  · refine le_trans (div_le_div₀ (hs.trans_le hu).le hu hl hr) ?_
    rcases le_total c d with h|h
    · rw [min_eq_left h, max_eq_right h]
      exact le_of_eq (by field_simp; ring)
    rw [min_eq_right h, max_eq_left h]
    exact le_of_eq (by field_simp)
  have h := (div_le_one (hc.trans_le (le_max_left c d))).mpr (min_le_max : min c d ≤ max c d)
  linarith

run_cmd do
  for result in #[``time_share,``harmonic_two,``harmonic_ratio] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve
