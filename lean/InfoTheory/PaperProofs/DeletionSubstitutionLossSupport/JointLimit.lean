import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Channel
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Diagonal
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Budget
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Grid
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Scales

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Real Filter Topology

/-- The two parameters are substitution bias and survival probability. -/
structure Path where
  ρ : ℕ → ℝ
  q : ℕ → ℝ
  bias : Tendsto ρ atTop (𝓝[>] 0)
  survival : ∀ᶠ n in atTop, q n ∈ Interior
  regime : Tendsto (fun n => (1-q n)/ρ n^3) atTop atTop

theorem path_exists : Nonempty Path := by
  obtain ⟨u,hu⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  have h0 : Tendsto u atTop (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  refine ⟨⟨u,fun _ => 1/2,hu,Eventually.of_forall fun _ => by constructor <;> norm_num,?_⟩⟩
  apply tendsto_atTop.2
  intro b
  have hb : Tendsto (fun i => b*u i^3) atTop (𝓝 0) := by
    simpa using (h0.pow 3).const_mul b
  filter_upwards [hu.eventually self_mem_nhdsWithin,
    hb.eventually (gt_mem_nhds (show (0:ℝ) < 1-1/2 by norm_num))] with i hi hbi
  exact (le_div_iff₀ (pow_pos (show 0 < u i from hi) 3)).mpr (le_of_lt hbi)

noncomputable def loss (p : Path) (n : ℕ) :=
  (revealed (p.ρ n) - capacity (p.ρ n) (p.q n)) /
  ((1-p.q n)^(1/5:ℝ)*p.ρ n^(12/5:ℝ))

/-- Fixed-grid hypothesis before simplification of the two error terms. -/
def Estimates (V : ℕ → ℝ) : Prop :=
  ∀ p : Path, ∀ T : ℕ, 2 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop,
      V T - (2*√(cell T)/lag T + 2000*(T:ℝ)^2*(lag T)^(1/5:ℝ)) - ε ≤ loss p n ∧
      loss p n ≤ V T + (log (2*exp 1*(4+2*√T/roundMesh T))/T +
        (roundMesh T + 2*√(cell T))*(1/lag T + 1/(2*(T:ℝ)^2)) + √T/(T:ℝ)^2) + ε

theorem joint_reduction {V : ℕ → ℝ} (h : Estimates V) :
    ∃ κ : ℝ, (∀ T : ℕ, 2 ≤ T → V T - leftErr T ≤ κ ∧ κ ≤ V T + rightErr T) ∧
      Tendsto V atTop (𝓝 κ) ∧ (∀ p : Path, Tendsto (loss p) atTop (𝓝 κ)) ∧
      Joint capacity κ := by
  letI : Nonempty Path := path_exists
  have hf (p : Path) : FixedGrid V (loss p) := by
    intro T ht ε he
    have ht' : (2:ℝ) ≤ T := by exact_mod_cast ht
    filter_upwards [h p T ht ε he] with n hn
    unfold leftErr rightErr
    constructor <;> linarith [hn.1, hn.2, lower_grid ht', upper_grid ht']
  obtain ⟨κ,hb,hv,hp⟩ := common_limit hf
  refine ⟨κ,hb,hv,hp,?_⟩
  intro q hq hd
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro u hu
  exact hp ⟨u,q ∘ u,hu,hu.eventually hq,hd.comp hu⟩

run_cmd do
  for result in #[``path_exists, ``joint_reduction] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
