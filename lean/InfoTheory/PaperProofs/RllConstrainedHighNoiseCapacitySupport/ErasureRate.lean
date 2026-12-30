import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureConverse

/-! Existence of the stationary BEC rate by subadditivity. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known.Operational Finset Filter
open scoped Topology
noncomputable section

def firstMask (m : ℕ) (M : Finset ℕ) := M.filter (· < m)
def lastMask (m : ℕ) (M : Finset ℕ) := (M.filter (m ≤ ·)).image (· - m)

theorem maskAvg_first (t : ℝ) (m n : ℕ) (f : Finset ℕ → ℝ) :
    maskAvg t (m+n) (fun M => f (firstMask m M)) = maskAvg t m f := by
  have hbase (k : ℕ) (hk : k ≤ m) (g : Finset ℕ → ℝ) :
      maskAvg t k (fun M => g (firstMask m M)) = maskAvg t k g := by
    induction k generalizing g with
    | zero => simp [maskAvg, firstMask]
    | succ k ih =>
      have h : ∀ M, firstMask m (insert k M) = insert k (firstMask m M) := by
        intro M
        simp [firstMask, filter_insert, show k < m from hk]
      simp only [maskAvg, h]
      rw [ih (by omega) g, ih (by omega) (fun M => g (insert k M))]
  induction n with
  | zero => exact hbase m le_rfl f
  | succ n ih =>
    have h : ∀ M, firstMask m (insert (m+n) M) = firstMask m M := by
      intro M
      simp [firstMask, filter_insert]
    rw [Nat.add_succ, maskAvg]
    simp only [h, ih]
    ring

theorem maskAvg_last (t : ℝ) (m n : ℕ) (f : Finset ℕ → ℝ) :
    maskAvg t (m+n) (fun M => f (lastMask m M)) = maskAvg t n f := by
  induction n generalizing f with
  | zero =>
    have hbase (k : ℕ) (hk : k ≤ m) :
        maskAvg t k (fun M => f (lastMask m M)) = f ∅ := by
      induction k with
      | zero => simp [maskAvg, lastMask]
      | succ k ih =>
        have h : ∀ M, lastMask m (insert k M) = lastMask m M := by
          intro M
          simp [lastMask, filter_insert, show ¬m ≤ k by omega]
        rw [maskAvg]
        simp only [h, ih (by omega)]
        ring
    exact hbase m le_rfl
  | succ n ih =>
    have h : ∀ M, lastMask m (insert (m+n) M) = insert n (lastMask m M) := by
      intro M
      simp [lastMask, filter_insert]
    rw [Nat.add_succ]
    simp only [maskAvg]
    simp only [h]
    rw [ih f, ih (fun M => f (insert n M))]

def windowH (S : StationaryInput) (n : ℕ) := obsH (S.law n) bitAt n

theorem windowH_subadd (S : StationaryInput) (m n : ℕ) (M : Finset ℕ) :
    windowH S (m+n) M ≤ windowH S m (firstMask m M) + windowH S n (lastMask m M) := by
  let P := S.law (m+n)
  let A := fun (x : Words (m+n)) (j : Fin m) => bitAt (0+j.val) x
  let B := fun (x : Words (m+n)) (j : Fin n) => bitAt (m+j.val) x
  let L := observed bitAt m (firstMask m M) ∘ A
  let R := observed bitAt n (lastMask m M) ∘ B
  let J := fun x => (L x, R x)
  let read := fun z : Words m × Words n => Fin.append z.1 z.2
  have he : read ∘ J = observed bitAt (m+n) M := by
    funext x
    have hl : L x = fun j => observed bitAt (m+n) M x (Fin.castAdd n j) := by
      funext j
      simp [L, A, firstMask, observed, bitAt, j.isLt,
        show j.val < m+n by omega]
    have hr : R x = fun j => observed bitAt (m+n) M x (Fin.natAdd m j) := by
      funext j
      have hm : j.val ∈ lastMask m M ↔ m+j.val ∈ M := by
        simp only [lastMask, mem_image, mem_filter]
        constructor
        · rintro ⟨k,⟨hk,hkm⟩,heq⟩
          rwa [show m+j.val = k by omega]
        · exact fun h => ⟨m+j.val, ⟨h, by omega⟩, by omega⟩
      simp [R, B, observed, bitAt, hm, j.isLt, show m+j.val < m+n by omega]
    change Fin.append (L x) (R x) = _
    rw [hl, hr, Fin.append_castAdd_natAdd]
  have h := (shannonEntropy_map_le read (P.map J)).trans (shannonEntropy_subadd _)
  rw [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq, map_comp_eq, map_comp_eq, he] at h
  change shannonEntropy _ ≤ shannonEntropy (P.map L) + shannonEntropy (P.map R) at h
  unfold L R at h
  rw [← map_comp_eq, ← map_comp_eq, show P.map A = S.law m from S.window (m+n) 0 m (by omega),
    show P.map B = S.law n from S.window (m+n) m n le_rfl] at h
  unfold windowH obsH
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

theorem bec_rate_exists (S : StationaryInput) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ R, Tendsto (fun n : ℕ => Real.log 2 * (bec t ht hu n).mutualInfo (S.law n) / n)
      atTop (𝓝 R) := by
  let a := fun n => Real.log 2 * (bec t ht hu n).mutualInfo (S.law n)
  have hs (m n : ℕ) (_hm : 0 < m) (_hn : 0 < n) : a (m+n) ≤ a m + a n := by
    have h := maskAvg_lower ht hu (m+n)
      (fun M => windowH S m (firstMask m M) + windowH S n (lastMask m M) - windowH S (m+n) M)
      (c := 0) (fun M => sub_nonneg.mpr (windowH_subadd S m n M))
    have hlin (k : ℕ) (f g w : Finset ℕ → ℝ) :
        maskAvg t k (fun M => f M + g M - w M) =
          maskAvg t k f + maskAvg t k g - maskAvg t k w := by
      induction k generalizing f g w with
      | zero => rfl
      | succ k ih =>
        simp only [maskAvg]
        rw [ih f g w, ih (fun M => f (insert k M)) (fun M => g (insert k M))
          (fun M => w (insert k M))]
        ring
    rw [hlin (m+n) (fun M => windowH S m (firstMask m M))
      (fun M => windowH S n (lastMask m M)) (windowH S (m+n)), maskAvg_first, maskAvg_last] at h
    unfold a
    rw [bec_mi, bec_mi, bec_mi]
    exact sub_nonneg.mp h
  have hn (n : ℕ) (_ : 0 < n) : (0:ℝ)*n ≤ a n := by
    rw [zero_mul]
    exact mul_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 2)).le (mutualInfo_nonneg _)
  exact ⟨_, fekete_subadditive_tendsto hs ⟨0,hn⟩⟩

/-- Lemma 4, erasure channel. One rate works for every admissible window.
No restriction on adjacent input symbols is necessary. -/
theorem bec_pair_converse (S : StationaryInput) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ R, Tendsto (fun n : ℕ => Real.log 2 * (bec t ht hu n).mutualInfo (S.law n) / n)
      atTop (𝓝 R) ∧ t*S.bias^2/2 ≤ t*Real.log 2-R ∧
      ∀ K : ℕ, 1 ≤ K → K*t ≤ 1/2 →
      (1-2*(K:ℝ)*t)*(t*S.bias^2/2) + t^2*(∑ j ∈ range K, deficit (S.r (j+1))) -
        (K:ℝ)^2*t^3 ≤ t*Real.log 2-R := by
  obtain ⟨R,hR⟩ := bec_rate_exists S ht hu
  exact ⟨R, hR, (stationary_bec_pair S ht hu R hR 0 (by simp)).1,
    fun K _ hK => (stationary_bec_pair S ht hu R hR K hK).2⟩

end
run_cmd do
  for result in #[``maskAvg_first, ``maskAvg_last, ``windowH_subadd, ``bec_rate_exists,
      ``bec_pair_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
