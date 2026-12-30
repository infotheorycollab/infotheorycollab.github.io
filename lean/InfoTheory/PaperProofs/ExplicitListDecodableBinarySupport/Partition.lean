import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Barrier

/-! Finite partitions realizing the BZ prefix up to one mesh width. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

variable {p b e : ℝ}

lemma star_right (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (he : e ∈ Ioc b (c p)) :
    (e-b)*f p e ≤ star p b e := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  have hpos := (star_nonneg p b e).trans_lt hr
  have hw := sub_pos.mpr he.1
  have hu := u_pos (show e ∈ Ico (0:ℝ) 1 from
    ⟨hb.trans he.1.le,he.2.trans_lt (c_maps hp).2⟩)
  have hf : f p e < 1 := sub_lt_self _ (div_pos hp.1 hu)
  have ha : r < e-b := hr'.trans (mul_lt_of_lt_one_right hw hf)
  refine hr.not_ge (le_star ⟨hpos,ha⟩ (lt_of_lt_of_le ?_
    (Q_lower ⟨hb,he.2.trans (c_maps hp).2.le,hpos,ha⟩)))
  rw [mul_comm,← div_lt_iff₀ hu]
  have hh := (div_lt_iff₀ hw).mpr (by rw [mul_comm];exact hr' : r < f p e * (e-b))
  unfold f at hh
  linarith

lemma prefix_piece (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (he : e ∈ Icc b (c p)) :
    (∫ x in b..e, f p x) ≤ (e-b)*f p b := by
  have hi := ((f_cont hp).mono (Icc_subset_Icc hb he.2)).intervalIntegrable_of_Icc (μ:=volume) he.1
  refine (intervalIntegral.integral_mono_on he.1 hi
    (intervalIntegrable_const (c:=f p b)) ?_).trans_eq ?_
  · intro x hx
    exact (f_strict hp).antitoneOn ⟨hb,he.1.trans he.2⟩
      ⟨hb.trans hx.1,hx.2.trans he.2⟩ hx.1
  · rw [intervalIntegral.integral_const,smul_eq_mul]

def Prefix (p b z : ℝ) := (b=0 ∧ z=0) ∨ Levels p b z

lemma Prefix.append {z : ℝ} (h : Prefix p b z) (he : e ∈ Ioc b 1) :
    Levels p e (z + star p b e) := by
  rcases h with ⟨rfl,rfl⟩ | h
  · rw [zero_add]; exact Levels.first he
  · exact Levels.next h he

lemma grid (hp : p ∈ Ioo (0:ℝ) (1/2)) {w : ℝ} (hw : 0 < w) (n : ℕ)
    (hn : n*w ≤ c p) :
    ∃ z, Prefix p (n*w) z ∧ (∫ x in (0:ℝ)..(n*w), f p x) + w * f p (n*w) ≤ z + w := by
  induction n with
  | zero =>
    refine ⟨0,Or.inl ⟨by simp,rfl⟩,?_⟩
    simp only [Nat.cast_zero,zero_mul,intervalIntegral.integral_same,zero_add,f_zero]
    nlinarith [hp.1]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    have hb : 0 ≤ (n:ℝ)*w := by positivity
    have he := lt_add_of_pos_right ((n:ℝ)*w) hw
    obtain ⟨z,hz,hi⟩ := ih (he.le.trans hn)
    refine ⟨_,Or.inr (hz.append ⟨he,hn.trans (c_maps hp).2.le⟩),?_⟩
    have hi₁ := ((f_cont hp).mono (Icc_subset_Icc le_rfl
      (he.le.trans hn))).intervalIntegrable_of_Icc (μ:=volume) hb
    have hi₂ := ((f_cont hp).mono (Icc_subset_Icc hb hn)).intervalIntegrable_of_Icc (μ:=volume) he.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    linarith only [hi,prefix_piece hp hb ⟨he.le,hn⟩,star_right hp hb ⟨he,hn⟩]

lemma Levels.le_M {z : ℝ} (h : Levels p e z) (hp : p ∈ Ioo (0:ℝ) (1/2)) : z ≤ M p := by
  have hu : ceiling p ∈ upperBounds (sums p) := by
    rintro y ⟨v,hv⟩
    exact (hv.bounds hp).2.2
  exact le_csSup ⟨_,hu⟩ (show z ∈ sums p from ⟨e,h⟩)

theorem two_phase (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : b ∈ Icc 0 (c p)) :
    (∫ x in (0:ℝ)..b, f p x) + star p b 1 ≤ M p := by
  have he : 1 ∈ Ioc b (1:ℝ) := ⟨hb.2.trans_lt (c_maps hp).2,le_rfl⟩
  rcases hb.1.eq_or_lt with h | h
  · subst b
    rw [intervalIntegral.integral_same,zero_add]
    exact (Levels.first he).le_M hp
  by_contra! hn
  let ε := (∫ x in (0:ℝ)..b, f p x) + star p b 1-M p
  have hε : 0 < ε := sub_pos.mpr hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (b/ε)
  have hn₀ := (div_pos h hε).trans hn'
  let w := b/n
  have hw : 0 < w := div_pos h hn₀
  have hwe : w < ε := (div_lt_iff₀ hn₀).mpr (by rw [mul_comm];exact (div_lt_iff₀ hε).mp hn')
  have heq : n*w = b := mul_div_cancel₀ _ hn₀.ne'
  obtain ⟨z,hz,hi⟩ := grid hp hw n (heq.le.trans hb.2)
  rw [heq] at hz hi
  have hf := (f_strict hp).antitoneOn hb (right_mem_Icc.mpr (c_maps hp).1.le) hb.2
  rw [f_end hp] at hf
  unfold ε at hwe
  linarith only [hi,hwe,(hz.append he).le_M hp,mul_nonneg hw.le hf]

open Lean in
run_cmd do
  for n in #[``star_right, ``prefix_piece, ``Prefix, ``Prefix.append, ``grid,
      ``Levels.le_M, ``two_phase] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
