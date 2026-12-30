import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FiniteLower
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
variable {b m : ℕ} {δ s T : ℝ} {u : Fin b → ℝ}

def sampleT (n : ℕ) := 250*(n+1)
def windowSize (n : ℕ) := 350*(n+1)*(sampleT n)^55
def testSize (n : ℕ) := 207*(n+1)*(sampleT n)^23

theorem sampleT_ge (n : ℕ) : 2 ≤ sampleT n := by unfold sampleT; omega
theorem sampleT_top : Tendsto sampleT atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by unfold sampleT; omega) tendsto_id

theorem windowSize_top : Tendsto windowSize atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  have ht := sampleT_ge n
  exact (show n ≤ 350*(n+1) by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem window_width (n : ℕ) : (windowSize n:ℝ)*cell (sampleT n) = 7/5 := by
  have ht : 0 < (sampleT n:ℝ) := by exact_mod_cast (show 0 < sampleT n from lt_of_lt_of_le (by norm_num) (sampleT_ge n))
  unfold windowSize cell
  push_cast
  field_simp
  unfold sampleT
  push_cast
  ring

theorem test_width (n : ℕ) : (testSize n:ℝ)*lag (sampleT n) = a₀ := by
  have ht : 0 < (sampleT n:ℝ) := by exact_mod_cast (show 0 < sampleT n from lt_of_lt_of_le (by norm_num) (sampleT_ge n))
  unfold testSize lag a₀
  push_cast
  field_simp
  unfold sampleT
  push_cast
  ring

noncomputable def correction (T : ℕ) :=
  3/2*(lag T/2 + a₀/2*(a₀/(T:ℝ)^2)) + 10/7*((7/5)/(T:ℝ))

set_option maxHeartbeats 500000 in
theorem finite_correction {T w k : ℕ} (ht : 2 ≤ T) (hw : (w:ℝ)*cell T = 7/5)
    (hk' : (k:ℝ)*lag T = a₀) (hp : 5/12 ≤ psiMean w) :
    2526575/10513552 ≤ value T + correction T := by
  have ht' : 2 ≤ (T:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (T:ℝ) := by linarith
  have hδ : 0 < cell T := by unfold cell; positivity
  have hs : 0 < lag T := by unfold lag; positivity
  have hh : 0 < w := by by_contra! e; have := Nat.eq_zero_of_le_zero e; norm_num [this] at hw
  have hb : w ≤ cells T := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (mul_le_mul_iff_left₀ hδ).mp
    rw [hw,(grid_size ht).1]
    exact (show 7/5 ≤ (T:ℝ) by linarith)
  haveI : NeZero (cells T) := ⟨by omega⟩
  have hk : k ≤ width T := by
    apply Nat.le_of_lt_succ
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply (mul_lt_mul_iff_left₀ hs).mp
    rw [hk',Nat.cast_succ,(grid_size ht).2]
    exact (show a₀ < (T:ℝ)^2 by unfold a₀; nlinarith only [ht'])
  obtain ⟨ν,hν,_⟩ := value_attained ht
  have he := objective_envelope hδ hs ν hh hb (hw) hp hk (hk')
  have ew : (w:ℝ)/cells T = (7/5)/(T:ℝ) := by
    rw [← hw]
    conv_rhs => rhs; rw [← (grid_size ht).1]
    rw [mul_div_mul_right _ _ hδ.ne']
  have ek : (k:ℝ)/(width T+1:ℝ) = a₀/(T:ℝ)^2 := by
    rw [← hk']
    conv_rhs => rhs; rw [← (grid_size ht).2]
    rw [mul_div_mul_right _ _ hs.ne']
  rw [(grid_size ht).1,ew,taperError,ek,add_assoc] at he
  rw [hν]
  exact he

theorem correction_limit : Tendsto correction atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  have h' : Tendsto (fun n : ℕ => lag n) atTop (𝓝 0) := by
    simpa [lag,one_div,inv_pow] using h.pow 24
  have h₂ : Tendsto (fun n : ℕ => a₀/(n:ℝ)^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,inv_pow] using (h.pow 2).const_mul a₀
  unfold correction
  simpa using (((h'.div_const 2).add (h₂.const_mul (a₀/2))).const_mul (3/2)).add
    ((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (7/5)).const_mul (10/7))

theorem coefficient_lower {κ : ℝ} (h : Tendsto value atTop (𝓝 κ)) :
    2526575/10513552 ≤ κ := by
  have he := (h.add correction_limit).comp sampleT_top
  rw [add_zero] at he
  apply ge_of_tendsto he
  filter_upwards [windowSize_top.eventually psi_grid] with n hn
  exact finite_correction (sampleT_ge n) (window_width n) (test_width n) hn

run_cmd do
  for result in #[``sampleT_ge, ``sampleT_top, ``windowSize_top, ``window_width, ``test_width, ``finite_correction, ``correction_limit, ``coefficient_lower] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
