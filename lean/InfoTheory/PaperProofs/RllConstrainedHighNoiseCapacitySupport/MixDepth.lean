import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalFinite
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalAreaLimit

/-! An explicit forecast window. A fourth root of the cell scale
many contraction steps suffice for the leading constant. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

def mixDepth (L : ℕ) := Nat.sqrt (Nat.sqrt L)
def mixFactor (n : ℕ) := mixCount n * (n+11)
def forecastHalf (n L : ℕ) := mixFactor n * L * mixDepth L
def mixResidual (n L : ℕ) := (1-mixEps (mixCount n))^mixDepth L

lemma mixDepth_le {L a : ℕ} : a ≤ mixDepth L ↔ a^4 ≤ L := by
  rw [mixDepth,Nat.le_sqrt',Nat.le_sqrt',← pow_mul]

lemma mixDepth_large {L : ℕ} (h : 1 ≤ L) : L ≤ 16*mixDepth L^4 := by
  have hp : 1 ≤ mixDepth L := mixDepth_le.mpr (by simpa using h)
  have ha : L < (mixDepth L+1)^4 := lt_of_not_ge (fun e =>
    Nat.not_succ_le_self _ (mixDepth_le.mpr e))
  exact ha.le.trans ((Nat.pow_le_pow_left (show mixDepth L+1 ≤ 2*mixDepth L by omega) 4).trans_eq
    (by rw [mul_pow]; rfl))

lemma mix_base (n : ℕ) : 0 ≤ 1-mixEps (mixCount n) ∧ 1-mixEps (mixCount n) < 1 := by
  have hn : 1 ≤ (mixCount n:ℝ) := by exact_mod_cast (show 1 ≤ mixCount n by unfold mixCount; omega)
  have he : 0 < 1/(8*(mixCount n:ℝ)) := by positivity
  have hu := pow_le_one₀ he.le (show 1/(8*(mixCount n:ℝ)) ≤ 1 from
    (div_le_iff₀ (by positivity)).mpr (by linarith)) (n := mixCount n-1)
  unfold mixEps
  exact ⟨by linarith,sub_lt_self _ (by positivity)⟩

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ}

lemma mixDepth_top (hl : Tendsto L l atTop) : Tendsto (fun i => mixDepth (L i)) l atTop :=
  tendsto_atTop.2 fun a => (hl.eventually (eventually_ge_atTop (a^4))).mono
    fun _ h => mixDepth_le.mpr h

lemma mixResidual_small (n : ℕ) (hl : Tendsto L l atTop) :
    Tendsto (fun i => (L i:ℝ)*mixResidual n (L i)) l (𝓝 0) := by
  obtain ⟨hb,hc⟩ := mix_base n
  have he := ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hb hc).comp
    (mixDepth_top hl)).const_mul 16
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards with i
    unfold mixResidual
    positivity
  filter_upwards [hl.eventually (eventually_ge_atTop 1)] with i hi
  simp only [Function.comp_apply,← mul_assoc,mixResidual]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mixDepth_large hi) (pow_nonneg hb _)

end
run_cmd do
  for result in #[``mixDepth_le, ``mixDepth_large, ``mix_base, ``mixDepth_top,
      ``mixResidual_small] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
