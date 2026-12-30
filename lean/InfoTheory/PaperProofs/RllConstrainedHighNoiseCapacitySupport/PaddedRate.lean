import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PaddedPhase
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BlockProjection

/-! The stationary random-phase source achieves at least the information
of its generating block divided by the block length plus one. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known.Operational Finset Filter
open scoped Topology
noncomputable section

variable {B : Type} [Fintype B] {n k : ℕ}

def fullCell (n k : ℕ) (a : Fin k) : Fin ((k+1)*(n+1)) :=
  ⟨a.val+1, by nlinarith [a.isLt]⟩

def fullSite (θ : Fin (n+1)) (ab : Fin k × Fin n) : Fin ((k+1)*(n+1)) :=
  ⟨ab.2.val+(n+1)*(ab.1.val+1)-θ.val, by
    have h : (n+1)*(ab.1.val+1) ≤ (n+1)*k := Nat.mul_le_mul_left (n+1) ab.1.isLt
    have hb := ab.2.isLt
    rw [Nat.mul_comm (k+1), Nat.mul_add (n+1) k, Nat.mul_one]
    omega⟩

lemma fullSite_eq (θ : Fin (n+1)) (a : Fin k) (b : Fin n) :
    θ.val+(fullSite θ (a,b)).val = b.val + (n+1)*(a.val+1) := by
  change θ.val+(b.val+(n+1)*(a.val+1)-θ.val) = _
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma fullSite_index (θ : Fin (n+1)) (a : Fin k) (b : Fin n) :
    paddedIndex θ (fullSite θ (a,b)) = fullCell n k a ∧
    (θ.val+(fullSite θ (a,b)).val)%(n+1) = b.val := by
  have hb : b.val < n+1 := by omega
  constructor
  · apply Fin.ext
    unfold paddedIndex fullCell
    simp only [fullSite_eq, Nat.add_mul_div_left _ _ (Nat.succ_pos n),
      Nat.div_eq_of_lt hb, zero_add]
  · rw [fullSite_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

lemma fullCell_injective (n k : ℕ) : Function.Injective (fullCell n k) := by
  intro a a' h
  have he := congrArg Fin.val h
  simp only [fullCell] at he
  exact Fin.ext (Nat.succ.inj he)

lemma fullSite_injective (θ : Fin (n+1)) : Function.Injective (fullSite (k := k) θ) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  obtain ⟨h1,h2⟩ := fullSite_index θ a b
  rw [h] at h1 h2
  exact Prod.ext (fullCell_injective n k (h1.symm.trans (fullSite_index θ a' b').1))
    (Fin.ext (h2.symm.trans (fullSite_index θ a' b').2))

lemma fullSite_law (P : ProbDist (Words n)) (θ : Fin (n+1)) (k : ℕ) :
    ((iidDist P ((k+1)*(n+1))).map (paddedRead θ _)).map
      (fun x (a : Fin k) (b : Fin n) => x (fullSite θ (a,b))) = iidDist P k := by
  rw [map_comp_eq]
  have e : (fun x (a : Fin k) (b : Fin n) => x (fullSite θ (a,b))) ∘
      paddedRead θ ((k+1)*(n+1)) =
      fun x a => x (fullCell n k a) := by
    funext x a b
    obtain ⟨hi,hb⟩ := fullSite_index θ a b
    simp [paddedRead, hi, hb, bitAt, b.isLt]
  rw [e]
  apply probDist_eq_of_pmf
  intro y
  exact product_read_pmf (fun _ => P) (fullCell n k) (fullCell_injective n k)
    (fun x a => x (fullCell n k a)) id Function.injective_id (fun _ _ => rfl) y

theorem padded_information (W : DMC Bool B) (P : ProbDist (Words n)) (k : ℕ) :
    k*(W.power n).mutualInfo P ≤
      (W.power ((k+1)*(n+1))).mutualInfo (paddedLaw P ((k+1)*(n+1))) := by
  let T := (k+1)*(n+1)
  refine phase_information_lower _ (ProbDist.uniform (α := Fin (n+1)))
    (fun θ => (iidDist P T).map (paddedRead θ T)) _ ?_ _ ?_
  · intro f
    rw [av_padded]
    refine sum_congr rfl fun θ _ => ?_
    dsimp only
    rw [show av ((iidDist P T).map (paddedRead θ T)) f =
      av (iidDist P T) (f ∘ paddedRead θ T) from (sum_pmf_mul_comp _ _ _).symm]
    simp [ProbDist.uniform, one_div,T]
  · intro θ
    exact complete_blocks_info W P _ (fullSite θ) (fullSite_injective θ) (fullSite_law P θ k)

theorem padded_rate_lower (W : DMC Bool B) (P : ProbDist (Words n)) (R : ℝ)
    (hr : Tendsto (fun m : ℕ => Real.log 2 * (W.power m).mutualInfo (paddedLaw P m) / m)
      atTop (𝓝 R)) :
    Real.log 2 * (W.power n).mutualInfo P / (n+1:ℝ) ≤ R := by
  let L := Real.log 2 * (W.power n).mutualInfo P / (n+1:ℝ)
  have hL : Tendsto (fun k : ℕ => (1-1/(k+1:ℝ))*L) atTop (𝓝 L) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat).mul_const L
  have hT : Tendsto (fun k : ℕ => (k+1)*(n+1)) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro k
    simp only [id_eq]
    nlinarith
  apply le_of_tendsto_of_tendsto hL (hr.comp hT)
  refine Eventually.of_forall fun k => ?_
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = Real.log 2 * (k*(W.power n).mutualInfo P) := by
      unfold L
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (padded_information W P k)
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

end

run_cmd do
  for result in #[``fullSite_eq, ``fullSite_index, ``fullCell_injective, ``fullSite_injective,
      ``fullSite_law, ``padded_information, ``padded_rate_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
