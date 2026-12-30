import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Inverse

/-! The multilevel capacity barrier. A partition is built by adjoining a
strictly larger endpoint. The two simultaneous bounds avoid choosing a
last active level in a limiting sequence. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set

def feasible (p b e : ℝ) := insert (0:ℝ) {r | r ∈ Ioo 0 (e-b) ∧ p < Q r b e}
def star (p b e : ℝ) := sSup (feasible p b e)

inductive Levels (p : ℝ) : ℝ → ℝ → Prop
  | first {e} (he : e ∈ Ioc (0:ℝ) 1) : Levels p e (star p 0 e)
  | next {b e z} (h : Levels p b z) (he : e ∈ Ioc b 1) : Levels p e (z + star p b e)

def sums (p : ℝ) := {z | ∃ e, Levels p e z}
def M (p : ℝ) := sSup (sums p)
def ceiling (p : ℝ) := c p - 2*p*(c p-RP p)

variable {p b e r z : ℝ}

lemma feasible_bdd (p b e : ℝ) : BddAbove (feasible p b e) := by
  refine ⟨max 0 (e-b),?_⟩
  rintro r (rfl|⟨hr,_⟩)
  · exact le_max_left _ _
  · exact hr.2.le.trans (le_max_right _ _)

theorem star_nonneg (p b e : ℝ) : 0 ≤ star p b e :=
  le_csSup (feasible_bdd p b e) (Or.inl rfl)

theorem le_star (hr : r ∈ Ioo (0:ℝ) (e-b)) (h : p < Q r b e) : r ≤ star p b e :=
  le_csSup (feasible_bdd p b e) (Or.inr ⟨hr,h⟩)

theorem star_le {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ r ∈ Ioo (0:ℝ) (e-b), p < Q r b e → r ≤ v) : star p b e ≤ v := by
  apply csSup_le (show (feasible p b e).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro r (rfl|⟨hr,hq⟩)
  · exact hv
  · exact h _ hr hq

theorem star_full (hp : p ∈ Ioo (0:ℝ) (1/2)) : star p 0 1 = RP p := by
  apply le_antisymm
  · refine star_le (RP_mem hp).1.le ?_
    intro r hr hq
    rw [sub_zero] at hr
    rw [Q_full hr] at hq
    exact ((lt_RP hp hr).mpr hq).le
  · rw [RP,(show {r | r ∈ Ioo (0:ℝ) 1 ∧ p < P r} = Ioo 0 (RP p) by
      ext r
      exact ⟨fun h => ⟨h.1.1,(lt_RP hp h.1).mpr h.2⟩,fun h => by
        have hr : r ∈ Ioo (0:ℝ) 1 := ⟨h.1,h.2.trans (RP_mem hp).2⟩
        exact ⟨hr,(lt_RP hp hr).mp h.2⟩⟩)]
    apply csSup_le (nonempty_Ioo.mpr (RP_mem hp).1)
    intro r hr
    have h : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,hr.2.trans (RP_mem hp).2⟩
    exact le_star (by simpa using h) (by rw [Q_full h]; exact (lt_RP hp h).mp hr.2)

lemma active_bounds (hp : p ∈ Ioo (0:ℝ) (1/2)) (w : Window r b e)
    (hq : p < Q r b e) :
    r ≤ (1-2*p)*(e-b) ∧ b+r < c p ∧ r ≤ RP p := by
  have hx := hq.trans_le (Q_upper w)
  have hd := w.pos.trans w.width
  have h₀ := div_pos w.pos hd
  have h₁ := (div_lt_one hd).mpr w.width
  have hu := u_maps w.idx
  have h₂ := hx.trans_le (mul_le_mul_of_nonneg_right hu.2.le (sub_nonneg.mpr h₁.le))
  have h₃ : p < u (b+r) := hx.trans_le (mul_le_of_le_one_right hu.1.le
    (by linarith))
  have hh := c_strict (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hu) h₃
  rw [c_u (Ioo_subset_Icc_self w.idx)] at hh
  exact ⟨(div_le_iff₀ hd).mp (by linarith),hh,
    ((lt_RP hp w.rate).mpr (hq.trans_le (Q_le_P w.left w.right w.rate))).le⟩

theorem star_width (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (he : e ∈ Ioc b 1) :
    star p b e ≤ (1-2*p)*(e-b) := by
  refine star_le (mul_nonneg (by linarith [hp.2]) (sub_nonneg.mpr he.1.le)) ?_
  exact fun r hr hq => (active_bounds hp ⟨hb,he.2,hr.1,hr.2⟩ hq).1

lemma append_bound (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (he : e ∈ Ioc b 1)
    (h₁ : z ≤ (1-2*p)*b) (h₂ : z ≤ ceiling p) :
    z+star p b e ≤ (1-2*p)*e ∧ z+star p b e ≤ ceiling p := by
  refine ⟨by linarith [star_width hp hb he],?_⟩
  rw [add_comm,← le_sub_iff_add_le]
  apply star_le (sub_nonneg.mpr h₂)
  intro r hr hq
  obtain ⟨_,hc,hrp⟩ := active_bounds hp ⟨hb,he.2,hr.1,hr.2⟩ hq
  unfold ceiling
  linarith [mul_le_mul_of_nonneg_left hc.le (by linarith [hp.2] : 0 ≤ 1-2*p),
    mul_le_mul_of_nonneg_left hrp hp.1.le]

theorem Levels.bounds (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Levels p e z) :
    0 < e ∧ z ≤ (1-2*p)*e ∧ z ≤ ceiling p := by
  induction h with
  | first he =>
    have hc : 0 ≤ ceiling p := by
      unfold ceiling
      nlinarith [(c_maps hp).1,hp.1,hp.2,(RP_mem hp).1]
    exact ⟨he.1,by simpa using append_bound hp le_rfl he (z:=0) (by simp) hc⟩
  | next h he ih => exact ⟨ih.1.trans he.1,append_bound hp ih.1.le he ih.2.1 ih.2.2⟩

theorem barrier (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    RP p ≤ M p ∧ M p ≤ c p - 2*p*(c p-RP p) ∧ c p - 2*p*(c p-RP p) < c p := by
  have h : RP p ∈ sums p := ⟨1,by rw [← star_full hp]; exact Levels.first ⟨zero_lt_one,le_rfl⟩⟩
  have hu : ceiling p ∈ upperBounds (sums p) := by
    rintro z ⟨e,he⟩
    exact (he.bounds hp).2.2
  exact ⟨le_csSup ⟨_,hu⟩ h,csSup_le ⟨_,h⟩ hu,
    sub_lt_self _ (mul_pos (by linarith [hp.1]) (sub_pos.mpr (RP_spec hp).1.2))⟩

open Lean in
run_cmd do
  for n in #[``feasible, ``star, ``Levels, ``sums, ``M,
      ``ceiling, ``feasible_bdd, ``star_nonneg, ``le_star, ``star_le,
      ``star_full, ``active_bounds, ``star_width, ``append_bound, ``Levels.bounds,
      ``barrier] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
