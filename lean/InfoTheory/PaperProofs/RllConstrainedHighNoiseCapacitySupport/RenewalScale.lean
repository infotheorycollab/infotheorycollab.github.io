import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalMarkov
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortChannels

/-! Lemma 9(c) and the actual rates of the renewal family. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

def renewalA (N : ℕ) := ((N:ℝ)+7)/(2*N+1)

theorem renewal_defect (n : ℕ) {L : ℕ} (hL : 3 ≤ L) :
    defectProbability (renewalSource n L) =
    (((n:ℝ)+1+7)/2) / (renewalBlocks n L).mean := by
  rw [renewalSource,defect_probability (Blocks.marked_legal (renewal_marked n hL)),renewal_mean]
  exact renewal_bias (by omega) n

variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {L : ι → ℕ} {r : ℝ}

lemma renewal_scale_large (ht : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale (t i)) l (𝓝 r)) :
    Tendsto L l atTop := by
  have hx := (ht.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ)<1/3)
  apply tendsto_atTop.2
  intro b
  filter_upwards [ht.eventually self_mem_nhdsWithin,
    hl.eventually (lt_mem_nhds (show r/2 < r by linarith)),
    (hx.const_mul (b:ℝ)).eventually (gt_mem_nhds (show (b:ℝ)*0 < r/2 by linarith))]
    with i hi hu hv
  have hp : 0 < t i := hi
  rw [corrScale,Real.rpow_neg hp.le,div_inv_eq_mul] at hu
  have h := lt_of_mul_lt_mul_right (hv.trans hu) (Real.rpow_pos_of_pos hp _).le
  exact_mod_cast h.le

theorem renewal_scaled_defect (n : ℕ) (ht : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale (t i)) l (𝓝 r)) :
    Tendsto (fun i => corrScale (t i)*defectProbability (renewalSource n (L i)))
      l (𝓝 (renewalA (n+1)/r)) := by
  have hx := (ht.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ)<1/3)
  have hd := (hl.const_mul ((n:ℝ)+1+1/2)).add (hx.const_mul 8)
  have he : renewalA (n+1)/r = (((n:ℝ)+1+7)/2)/(((n:ℝ)+1+1/2)*r+8*0) := by
    unfold renewalA
    push_cast
    field_simp
    ring
  rw [he]
  refine (tendsto_const_nhds.div hd (by positivity)).congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin,
    (renewal_scale_large ht hr hl).eventually (eventually_ge_atTop 3)] with i hi hL
  have hp : 0 < t i := hi
  rw [Pi.div_apply,renewal_defect n hL,renewal_mean,corrScale,Real.rpow_neg hp.le,div_inv_eq_mul]
  have hn := Real.rpow_pos_of_pos hp (1/3:ℝ)
  field_simp

theorem renewal_rate {n L m : ℕ} (hL : 3 ≤ L) (hm : (n+2)*L+11 ≤ m)
    {Y : Type} [Fintype Y] {W : DMC Bool Y} (hw : StationaryReduction W) :
    RateLimit W (renewalSource n L) (stationaryNats W (renewalSource n L)) ∧
    stationaryNats W (renewalSource n L) ∈ markovRates W m := by
  obtain ⟨R,hR,_⟩ := hw.2.2.1 (renewalSource n L) (Blocks.marked_legal (renewal_marked n hL))
  rw [rate_nats hR]
  exact ⟨hR,renewal_rate_mem hL W hm hR⟩

end
run_cmd do
  for result in #[``renewal_defect, ``renewal_scale_large, ``renewal_scaled_defect, ``renewal_rate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
