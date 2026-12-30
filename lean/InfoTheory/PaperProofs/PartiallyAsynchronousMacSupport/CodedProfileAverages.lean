import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfileInformation
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfilePrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteSum

/-! Rational-code averages for the discrete delay and bin calculations. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching (WeightTable)
open InfoTheory.PaperProofs.MacMaxErrorSwitching.FiniteErrorTables (encodeWeights)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational sumRationalCodes sumRationalCodes_primrec decode_sumRationalCodes
   addRationalCode addRationalCode_primrec decode_addRationalCode)

def codedProfileMean (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  codedProfileScale 1 m (sumRationalCodes ((List.range m).map f))

theorem codedProfileMean_primrec {A : Type*} [Primcodable A] {m : A → ℕ} {f : A → ℕ → ℕ}
    (hm : Primrec m) (hf : Primrec₂ f) :
    Primrec (fun a => codedProfileMean (m a) (f a)) :=
  codedProfileScale_primrec (Primrec.const 1) hm
    (sumRationalCodes_primrec.comp (Primrec.list_map (Primrec.list_range.comp hm) hf))

theorem decode_codedProfileMean {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    (decodeBudgetRational (codedProfileMean m f) : ℝ) =
      (1 / (m : ℝ)) * ∑ i : Fin m, (decodeBudgetRational (f i.val) : ℝ) := by
  rw [codedProfileMean, decode_codedProfileScale 1 m _ hm, decode_sumRationalCodes, List.map_map]
  have heq : (List.range m).map (decodeBudgetRational ∘ f) =
      List.ofFn (fun i : Fin m => decodeBudgetRational (f i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [heq, List.sum_ofFn]
  push_cast
  simp

theorem codedProfileMean_error {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) (g : Fin m → ℝ)
    {e : ℝ} (he : ∀ i : Fin m, |(decodeBudgetRational (f i.val) : ℝ) - g i| ≤ e) :
    |(decodeBudgetRational (codedProfileMean m f) : ℝ) - (1 / (m : ℝ)) * ∑ i : Fin m, g i| ≤ e := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [decode_codedProfileMean hm, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (m : ℝ))]
  calc
    _ ≤ (1 / (m : ℝ)) * ∑ i : Fin m, |(decodeBudgetRational (f i.val) : ℝ) - g i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (m : ℝ)) * ((m : ℝ) * e) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => he i)
    _ = e := by field_simp

/-- Profile score averaged across phases after applying a specified phase shift. -/
def codedProfileAtShift (n : ℕ) (v : WeightTable) (shape : ℕ × ℕ × ℕ)
    (m k p q s : ℕ) (shift : ℕ → ℕ) : ℕ :=
  codedProfileMean m fun i => codedProfileInformation n v shape k p q i (shift i) s

theorem codedProfileAtShift_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {n m k p q s : A → ℕ}
    {shift : A → ℕ → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hshape : Primrec shape) (hm : Primrec m)
    (hk : Primrec k) (hp : Primrec p) (hq : Primrec q) (hs : Primrec s) (hshift : Primrec₂ shift) :
    Primrec (fun a => codedProfileAtShift (n a) (v a) (shape a) (m a) (k a) (p a) (q a) (s a) (shift a)) :=
  codedProfileMean_primrec hm (codedProfileInformation_primrec (hn.comp Primrec.fst)
    (hv.comp Primrec.fst) (hshape.comp Primrec.fst) (hk.comp Primrec.fst) (hp.comp Primrec.fst)
    (hq.comp Primrec.fst) Primrec.snd hshift (hs.comp Primrec.fst)).to₂

theorem codedProfileAtShift_error {k₁ k₂ kY m k n : ℕ}
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (p : Fin m → SimplexCounts (Fin k₁) k)
    (q : Fin m → SimplexCounts (Fin k₂) k) (S : SubsetId) (s : ℤ)
    (shift : ℕ → ℕ) (hshift : ∀ i : Fin m, shift i.val = (profileGridShift hm i s).val) :
    |(decodeBudgetRational (codedProfileAtShift n (encodeWeights v) (k₁, k₂, kY) m k
        (encodeCodedPhaseProfile p).val (encodeCodedPhaseProfile q).val (profileSubsetCode S) shift) : ℝ) -
      profileGridDelay hm W S (fun i => (p i).toProbDist hk) (fun i => (q i).toProbDist hk) s| ≤
      4 * (1 / (n : ℝ)) := by
  unfold codedProfileAtShift profileGridDelay
  apply codedProfileMean_error hm
  intro i
  simpa only [hshift i] using
    codedProfileInformation_error W v hv hw hk hn p q i (profileGridShift hm i s) S

/-- One lower-grid delay value. `r` represents the signed delay `r-d`. -/
def codedProfileLowerDelay (n : ℕ) (v : WeightTable) (shape : ℕ × ℕ × ℕ)
    (m k p q s d r : ℕ) : ℕ :=
  codedProfileAtShift n v shape m k p q s (fun i => codedLowerProfileShift m d i r)

theorem codedProfileLowerDelay_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {n m k p q s d r : A → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hshape : Primrec shape) (hm : Primrec m)
    (hk : Primrec k) (hp : Primrec p) (hq : Primrec q) (hs : Primrec s) (hd : Primrec d)
    (hr : Primrec r) :
    Primrec (fun a => codedProfileLowerDelay (n a) (v a) (shape a) (m a) (k a) (p a) (q a)
      (s a) (d a) (r a)) :=
  codedProfileAtShift_primrec hn hv hshape hm hk hp hq hs
    (codedLowerProfileShift_primrec (hm.comp Primrec.fst) (hd.comp Primrec.fst) Primrec.snd
      (hr.comp Primrec.fst)).to₂

theorem codedProfileLowerDelay_error {k₁ k₂ kY m k n d : ℕ}
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (hd : d ≤ m)
    (p : Fin m → SimplexCounts (Fin k₁) k) (q : Fin m → SimplexCounts (Fin k₂) k)
    (S : SubsetId) (r : ℕ) :
    |(decodeBudgetRational (codedProfileLowerDelay n (encodeWeights v) (k₁, k₂, kY) m k
        (encodeCodedPhaseProfile p).val (encodeCodedPhaseProfile q).val (profileSubsetCode S) d r) : ℝ) -
      profileGridDelay hm W S (fun i => (p i).toProbDist hk) (fun i => (q i).toProbDist hk)
        ((r : ℤ) - (d : ℤ))| ≤ 4 * (1 / (n : ℝ)) :=
  codedProfileAtShift_error W v hv hw hm hk hn p q S _ _
    (fun i => codedLowerProfileShift_eq hm hd i r)

/-- One lattice endpoint inside a translated upper bin. -/
def codedProfileUpperPoint (n : ℕ) (v : WeightTable) (shape : ℕ × ℕ × ℕ)
    (t k p q s z r : ℕ) : ℕ :=
  codedProfileAtShift n v shape (t * t) k p q s (fun i => codedUpperProfileShift t z i r)

theorem codedProfileUpperPoint_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {n t k p q s z r : A → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hshape : Primrec shape) (ht : Primrec t)
    (hk : Primrec k) (hp : Primrec p) (hq : Primrec q) (hs : Primrec s) (hz : Primrec z)
    (hr : Primrec r) :
    Primrec (fun a => codedProfileUpperPoint (n a) (v a) (shape a) (t a) (k a) (p a) (q a)
      (s a) (z a) (r a)) :=
  codedProfileAtShift_primrec hn hv hshape (Primrec.nat_mul.comp ht ht) hk hp hq hs
    (codedUpperProfileShift_primrec (ht.comp Primrec.fst) (hz.comp Primrec.fst) Primrec.snd
      (hr.comp Primrec.fst)).to₂

theorem codedProfileUpperPoint_error {k₁ k₂ kY t k n : ℕ}
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (ht : 0 < t) (hk : 0 < k) (hn : 0 < n)
    (p : Fin (t * t) → SimplexCounts (Fin k₁) k) (q : Fin (t * t) → SimplexCounts (Fin k₂) k)
    (S : SubsetId) (z r : ℕ) :
    |(decodeBudgetRational (codedProfileUpperPoint n (encodeWeights v) (k₁, k₂, kY) t k
        (encodeCodedPhaseProfile p).val (encodeCodedPhaseProfile q).val (profileSubsetCode S) z r) : ℝ) -
      profileGridDelay (Nat.mul_pos ht ht) W S (fun i => (p i).toProbDist hk) (fun i => (q i).toProbDist hk)
        (((z : ℤ) - (t : ℤ)) * (t : ℤ) + (r : ℤ))| ≤ 4 * (1 / (n : ℝ)) :=
  codedProfileAtShift_error W v hv hw (Nat.mul_pos ht ht) hk hn p q S _ _
    (fun i => codedUpperProfileShift_eq ht z i r)

/-- The normalized trapezoidal average in one upper bin. -/
def codedProfileUpperBin (n : ℕ) (v : WeightTable) (shape : ℕ × ℕ × ℕ) (t k p q s z : ℕ) : ℕ :=
  codedProfileMean t fun r =>
    codedProfileScale 1 2 (addRationalCode (codedProfileUpperPoint n v shape t k p q s z r,
      codedProfileUpperPoint n v shape t k p q s z (r + 1)))

theorem codedProfileUpperBin_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {n t k p q s z : A → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hshape : Primrec shape) (ht : Primrec t)
    (hk : Primrec k) (hp : Primrec p) (hq : Primrec q) (hs : Primrec s) (hz : Primrec z) :
    Primrec (fun a => codedProfileUpperBin (n a) (v a) (shape a) (t a) (k a) (p a) (q a)
      (s a) (z a)) := by
  have hpoint {r : A × ℕ → ℕ} (hr : Primrec r) := codedProfileUpperPoint_primrec
    (hn.comp Primrec.fst) (hv.comp Primrec.fst) (hshape.comp Primrec.fst) (ht.comp Primrec.fst)
    (hk.comp Primrec.fst) (hp.comp Primrec.fst) (hq.comp Primrec.fst) (hs.comp Primrec.fst)
    (hz.comp Primrec.fst) hr
  exact codedProfileMean_primrec ht
    (codedProfileScale_primrec (Primrec.const 1) (Primrec.const 2)
      (addRationalCode_primrec.comp ((hpoint Primrec.snd).pair (hpoint (Primrec.succ.comp Primrec.snd))))).to₂

private lemma integerBinSum {t : ℕ} (j : ℤ) (g : ℤ → ℝ) :
    ∑ r : Fin t, g (j * (t : ℤ) + (r.val : ℤ)) =
      ∑ s ∈ Finset.Ico (j * (t : ℤ)) ((j + 1) * (t : ℤ)), g s := by
  have htop : (j + 1) * (t : ℤ) = j * (t : ℤ) + (t : ℤ) := by ring
  rw [htop]
  refine Finset.sum_bij (fun r _ => j * (t : ℤ) + (r.val : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r _
    have hr : (r.val : ℤ) < t := by exact_mod_cast r.isLt
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro r _ r' _ h
    apply Fin.ext
    omega
  · intro s hs
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hs
    have hd : 0 ≤ s - j * (t : ℤ) := by omega
    let r := (s - j * (t : ℤ)).toNat
    have hr : (r : ℤ) = s - j * (t : ℤ) := Int.toNat_of_nonneg hd
    have hlt : r < t := by omega
    exact ⟨⟨r, hlt⟩, Finset.mem_univ _, by change j * (t : ℤ) + (r : ℤ) = s; omega⟩

theorem codedProfileUpperBin_error {k₁ k₂ kY t k n : ℕ}
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (ht : 0 < t) (hk : 0 < k) (hn : 0 < n)
    (p : Fin (t * t) → SimplexCounts (Fin k₁) k) (q : Fin (t * t) → SimplexCounts (Fin k₂) k)
    (S : SubsetId) (z : ℕ) :
    |(decodeBudgetRational (codedProfileUpperBin n (encodeWeights v) (k₁, k₂, kY) t k
        (encodeCodedPhaseProfile p).val (encodeCodedPhaseProfile q).val (profileSubsetCode S) z) : ℝ) -
      profileGridBin ht W S (fun i => (p i).toProbDist hk) (fun i => (q i).toProbDist hk)
        ((z : ℤ) - (t : ℤ))| ≤ 4 * (1 / (n : ℝ)) := by
  let j := (z : ℤ) - (t : ℤ)
  let g := profileGridDelay (Nat.mul_pos ht ht) W S (fun i => (p i).toProbDist hk)
    (fun i => (q i).toProbDist hk)
  let f := codedProfileUpperPoint n (encodeWeights v) (k₁, k₂, kY) t k
    (encodeCodedPhaseProfile p).val (encodeCodedPhaseProfile q).val (profileSubsetCode S) z
  let e : ℝ := 4 * (1 / (n : ℝ))
  have h (r : ℕ) : |(decodeBudgetRational (f r) : ℝ) - g (j * (t : ℤ) + (r : ℤ))| ≤ e :=
    codedProfileUpperPoint_error W v hv hw ht hk hn p q S z r
  have hsum : (1 / (t : ℝ)) * ∑ r : Fin t,
      (1 / 2 : ℝ) * (g (j * (t : ℤ) + (r.val : ℤ)) + g (j * (t : ℤ) + (r.val : ℤ) + 1)) =
      profileGridBin ht W S (fun i => (p i).toProbDist hk) (fun i => (q i).toProbDist hk) j := by
    unfold profileGridBin
    change _ = (1 / (2 * (t : ℝ))) * ∑ s ∈ Finset.Ico (j * (t : ℤ)) ((j + 1) * (t : ℤ)), (g s + g (s + 1))
    rw [← Finset.mul_sum, ← mul_assoc, integerBinSum j (fun s => g s + g (s + 1))]
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    field_simp
  unfold codedProfileUpperBin
  rw [← hsum]
  apply codedProfileMean_error ht
  intro r
  have h' : |(decodeBudgetRational (f (r.val + 1)) : ℝ) - g (j * (t : ℤ) + (r.val : ℤ) + 1)| ≤ e := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h (r.val + 1)
  rw [decode_codedProfileScale 1 2 _ (by norm_num), decode_addRationalCode]
  push_cast
  change |(1 / 2 : ℝ) * ((decodeBudgetRational (f r.val) : ℝ) + decodeBudgetRational (f (r.val + 1))) -
    (1 / 2 : ℝ) * (g (j * (t : ℤ) + (r.val : ℤ)) + g (j * (t : ℤ) + (r.val : ℤ) + 1))| ≤ e
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [show (decodeBudgetRational (f r.val) : ℝ) + decodeBudgetRational (f (r.val + 1)) -
      (g (j * (t : ℤ) + (r.val : ℤ)) + g (j * (t : ℤ) + (r.val : ℤ) + 1)) =
    ((decodeBudgetRational (f r.val) : ℝ) - g (j * (t : ℤ) + (r.val : ℤ))) +
      ((decodeBudgetRational (f (r.val + 1)) : ℝ) - g (j * (t : ℤ) + (r.val : ℤ) + 1)) by ring]
  have hpair := (abs_add_le _ _).trans (add_le_add (h r.val) h')
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileMean_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.decode_codedProfileMean,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileMean_error,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileLowerDelay_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileLowerDelay_error,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileUpperBin_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileUpperBin_error] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
