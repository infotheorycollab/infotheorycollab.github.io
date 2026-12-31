import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.EntropyRegion

/-!
# Heralded network coding: the Gibbs–Markov principle

For a heralded restriction `H`, the catalyst-conditional entropy profile of its Gibbs measure
(`Net.profile H hq`) is a polymatroid with wire caps `log D`, message caps `log q`, joint message
entropy at least `a log q - log r`, and it satisfies the Markov equality across every vertex
bipartition (`profileProps`).

The proof uses a small toolkit on pushforwards of finite distributions:
* functional dependence on the support gives entropy inequalities (`ent_le_of_det`);
* factorization of a law on a "rectangle" gives conditional independence
  (`condMutualInfo_eq_zero_of_factor`, `ent_CI_of_rect`);
* a law that is constant on its support has entropy `log` of the support size.
-/

open scoped BigOperators
open Finset InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.Gibbs

/-! ### General toolkit on finite distributions -/

section General

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

lemma probDist_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

open Classical in
lemma map_pmf (P : ProbDist Ω) (f : Ω → α) (a : α) :
    (P.map f).pmf a = ∑ ω, if f ω = a then P.pmf ω else 0 := by
  unfold ProbDist.map; convert rfl

lemma map_congr_support (P : ProbDist Ω) {f g : Ω → α}
    (h : ∀ ω, P.pmf ω ≠ 0 → f ω = g ω) : P.map f = P.map g := by
  classical
  apply probDist_ext; intro a
  rw [map_pmf, map_pmf]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hω : P.pmf ω = 0
  · simp [hω]
  · rw [h ω hω]

lemma nonempty_of_probDist (P : ProbDist Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := P.sum_one
  simp at this

/-- `f` determines `g` on the support of `P`. -/
def Determines (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : Prop :=
  ∀ ω ω', P.pmf ω ≠ 0 → P.pmf ω' ≠ 0 → f ω = f ω' → g ω = g ω'

theorem ent_le_of_det (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Determines P f g) :
    shannonEntropy (P.map g) ≤ shannonEntropy (P.map f) := by
  classical
  obtain ⟨ω₀⟩ := nonempty_of_probDist P
  let φ : α → β := fun a =>
    if hx : ∃ ω, f ω = a ∧ P.pmf ω ≠ 0 then g hx.choose else g ω₀
  have hφ : ∀ ω, P.pmf ω ≠ 0 → g ω = φ (f ω) := by
    intro ω hω
    have hx : ∃ ω', f ω' = f ω ∧ P.pmf ω' ≠ 0 := ⟨ω, rfl, hω⟩
    simp only [φ, dif_pos hx]
    exact h ω _ hω hx.choose_spec.2 hx.choose_spec.1.symm
  rw [map_congr_support P hφ]
  have : P.map (fun ω => φ (f ω)) = (P.map f).map φ := (map_comp_eq P f φ).symm
  rw [this]
  exact shannonEntropy_map_le φ _

theorem ent_eq_of_det (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h₁ : Determines P f g)
    (h₂ : Determines P g f) : shannonEntropy (P.map f) = shannonEntropy (P.map g) :=
  le_antisymm (ent_le_of_det P g f h₂) (ent_le_of_det P f g h₁)

/-- Global version: the kernels of `f` and `g` agree. -/
theorem ent_eq_of_ker (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω ω', f ω = f ω' ↔ g ω = g ω') : shannonEntropy (P.map f) = shannonEntropy (P.map g) :=
  ent_eq_of_det P f g (fun ω ω' _ _ e => (h ω ω').1 e) (fun ω ω' _ _ e => (h ω ω').2 e)

lemma snd_map_pair (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    (P.map (fun ω => (f ω, g ω))).snd = P.map g := by
  classical
  apply probDist_ext; intro b
  show ∑ a, (P.map (fun ω => (f ω, g ω))).pmf (a, b) = _
  simp_rw [map_pmf]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hb : g ω = b
  · simp [hb]
  · simp [hb]

/-- `H(f, g) - H(g) ≤ log |α|`. -/
theorem ent_pair_sub_le [Nonempty α] (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    shannonEntropy (P.map (fun ω => (f ω, g ω))) - shannonEntropy (P.map g) ≤
      log2 (Fintype.card α : ℝ) := by
  have := condEntropy_le_log2_card (P.map (fun ω => (f ω, g ω)))
  unfold condEntropy at this
  rwa [snd_map_pair] at this

/-- A law that is constant (`c`) on a finite set `T` and zero off it has entropy `log |T|`. -/
theorem ent_of_const_on (P : ProbDist α) (T : Finset α) (c : ℝ)
    (hT : ∀ a ∈ T, P.pmf a = c) (h0 : ∀ a ∉ T, P.pmf a = 0) :
    shannonEntropy P = log2 (T.card : ℝ) := by
  classical
  have hsum : c * T.card = 1 := by
    rw [← P.sum_one, ← Finset.sum_subset (Finset.subset_univ T) (fun a _ ha => h0 a ha)]
    rw [Finset.sum_congr rfl hT]; simp [mul_comm]
  have hc : 0 < c := by
    rcases lt_trichotomy c 0 with h | h | h
    · exfalso
      have : c * (T.card : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
      linarith
    · rw [h] at hsum; simp at hsum
    · exact h
  have hterm : ∀ a, negPLogP (P.pmf a) = P.pmf a * (-log2 c) := by
    intro a
    by_cases ha : a ∈ T
    · rw [hT a ha]; simp [negPLogP, not_le.mpr hc]
    · rw [h0 a ha]; simp [negPLogP]
  unfold shannonEntropy
  simp_rw [hterm]
  rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hcard : (T.card : ℝ) = c⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  rw [hcard]
  unfold log2; rw [Real.log_inv]; ring

lemma map_pmf_three_fst (P : ProbDist (α × β × γ)) (x : α) (z : γ) :
    (P.map (fun t => (t.1, t.2.2))).pmf (x, z) = ∑ y, P.pmf (x, y, z) := by
  classical
  rw [map_pmf, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single z]
    · simp
    · intro z' hz; simp [hz]
  · intro x' hx
    exact Finset.sum_eq_zero fun p _ => by simp [hx]

lemma map_pmf_three_snd (P : ProbDist (α × β × γ)) (y : β) (z : γ) :
    (P.map (fun t => (t.2.1, t.2.2))).pmf (y, z) = ∑ x, P.pmf (x, y, z) := by
  classical
  rw [map_pmf, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single y]
  · rw [Fintype.sum_eq_single z]
    · simp
    · intro z' hz; simp [hz]
  · intro y' hy
    exact Finset.sum_eq_zero fun p _ => by simp [hy]

lemma map_pmf_three_z (P : ProbDist (α × β × γ)) (z : γ) :
    (P.map (fun t => t.2.2)).pmf z = ∑ x, ∑ y, P.pmf (x, y, z) := by
  classical
  rw [map_pmf, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single z]
  · simp
  · intro z' hz; simp [hz]

/-- Factorization implies conditional independence (Lauritzen, *Graphical Models*, Prop. 3.8). -/
theorem condMutualInfo_eq_zero_of_factor (P : ProbDist (α × β × γ)) (F : α → γ → ℝ)
    (G : β → γ → ℝ) (hP : ∀ x y z, P.pmf (x, y, z) = F x z * G y z) : condMutualInfo P = 0 := by
  classical
  rw [condMutualInfo_eq_zero_iff]
  apply probDist_ext
  rintro ⟨x, y, z⟩
  have hxz := map_pmf_three_fst P x z
  have hyz := map_pmf_three_snd P y z
  have hz := map_pmf_three_z P z
  simp only [condIndepDist]
  rw [hxz, hyz, hz]
  simp_rw [hP]
  split_ifs with h0
  · -- the slice has zero mass
    have hle : P.pmf (x, y, z) ≤ ∑ x', ∑ y', P.pmf (x', y', z) := by
      calc P.pmf (x, y, z) ≤ ∑ y', P.pmf (x, y', z) :=
            Finset.single_le_sum (f := fun y' => P.pmf (x, y', z)) (fun _ _ => P.nonneg _)
              (Finset.mem_univ y)
        _ ≤ ∑ x', ∑ y', P.pmf (x', y', z) :=
            Finset.single_le_sum (f := fun x' => ∑ y', P.pmf (x', y', z))
              (fun _ _ => Finset.sum_nonneg fun _ _ => P.nonneg _) (Finset.mem_univ x)
    simp_rw [hP] at hle
    have := P.nonneg (x, y, z)
    rw [hP] at this
    linarith
  · have hfac : ∑ x', ∑ y', F x' z * G y' z = (∑ x', F x' z) * ∑ y', G y' z := by
      rw [Finset.sum_mul_sum]
    rw [hfac] at h0 ⊢
    have hF : (∑ x', F x' z) ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hG : (∑ y', G y' z) ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    field_simp

/-- Conditional independence for a factorizing law whose coordinate map has rectangular range. -/
theorem ent_CI_of_rect (P : ProbDist Ω) (fX : Ω → α) (fY : Ω → β) (fZ : Ω → γ)
    (hinj : ∀ ω ω', fX ω = fX ω' → fY ω = fY ω' → fZ ω = fZ ω' → ω = ω')
    (hrect : ∀ ω₁ ω₂, ∃ ω, fX ω = fX ω₁ ∧ fY ω = fY ω₂ ∧ fZ ω = fZ ω₁)
    (F G : Ω → ℝ) (hFG : ∀ ω, P.pmf ω = F ω * G ω)
    (hF : ∀ ω ω', fX ω = fX ω' → fZ ω = fZ ω' → F ω = F ω')
    (hG : ∀ ω ω', fY ω = fY ω' → fZ ω = fZ ω' → G ω = G ω') :
    shannonEntropy (P.map fun ω => (fX ω, fZ ω)) + shannonEntropy (P.map fun ω => (fY ω, fZ ω)) =
      shannonEntropy (P.map fun ω => (fX ω, fY ω, fZ ω)) + shannonEntropy (P.map fZ) := by
  classical
  let Q := P.map fun ω => (fX ω, fY ω, fZ ω)
  let F' : α → γ → ℝ := fun x z =>
    if h : ∃ ω, fX ω = x ∧ fZ ω = z then F h.choose else 0
  let G' : β → γ → ℝ := fun y z =>
    if h : ∃ ω, fY ω = y ∧ fZ ω = z then G h.choose else 0
  have hQ : ∀ x y z, Q.pmf (x, y, z) = F' x z * G' y z := by
    intro x y z
    show (P.map fun ω => (fX ω, fY ω, fZ ω)).pmf (x, y, z) = _
    rw [map_pmf]
    by_cases hex : ∃ ω₀, fX ω₀ = x ∧ fY ω₀ = y ∧ fZ ω₀ = z
    · obtain ⟨ω₀, hx, hy, hz⟩ := hex
      rw [Fintype.sum_eq_single ω₀]
      · have h1 : ∃ ω, fX ω = x ∧ fZ ω = z := ⟨ω₀, hx, hz⟩
        have h2 : ∃ ω, fY ω = y ∧ fZ ω = z := ⟨ω₀, hy, hz⟩
        simp only [hx, hy, hz, if_true, F', G', dif_pos h1, dif_pos h2, hFG]
        congr 1
        · exact hF _ _ (hx.trans h1.choose_spec.1.symm) (hz.trans h1.choose_spec.2.symm)
        · exact hG _ _ (hy.trans h2.choose_spec.1.symm) (hz.trans h2.choose_spec.2.symm)
      · intro ω hω
        rw [if_neg]
        intro he
        simp only [Prod.mk.injEq] at he
        exact hω (hinj _ _ (he.1.trans hx.symm) (he.2.1.trans hy.symm) (he.2.2.trans hz.symm))
    · rw [Finset.sum_eq_zero]
      · simp only [F', G']
        split_ifs with h1 h2
        · exfalso
          obtain ⟨ω, h₁, h₂, h₃⟩ := hrect h1.choose h2.choose
          exact hex ⟨ω, h₁.trans h1.choose_spec.1, h₂.trans h2.choose_spec.1,
            h₃.trans h1.choose_spec.2⟩
        · simp
        · simp
        · simp
      · intro ω _
        rw [if_neg]
        intro he
        simp only [Prod.mk.injEq] at he
        exact hex ⟨ω, he.1, he.2.1, he.2.2⟩
  have hci := condMutualInfo_eq_zero_of_factor Q F' G' hQ
  unfold condMutualInfo at hci
  dsimp only at hci
  have e1 : Q.map (fun t => (t.1, t.2.2)) = P.map fun ω => (fX ω, fZ ω) := map_comp_eq _ _ _
  have e2 : Q.map (fun t => (t.2.1, t.2.2)) = P.map fun ω => (fY ω, fZ ω) := map_comp_eq _ _ _
  have e3 : Q.map (fun t => t.2.2) = P.map fZ := map_comp_eq _ _ _
  rw [e1, e2, e3] at hci
  linarith

end General

/-! ### Gibbs–Markov principle (Lemma 1) -/

section GibbsMarkov

open InfoTheory.PaperProofs.HeraldedNetworkCoding

variable {N : Net} {q D r : ℕ}

private lemma subsetEntropyVec_gibbsDist_eq (H : N.Heralded q D r) (hq : 0 < q)
    (S : Finset (Fin (N.a + N.b + 1))) :
    subsetEntropyVec (N.gibbsDist H hq) S =
      shannonEntropy ((N.gibbsOmega H hq).map (fun ω => fun i : S => Net.enc ω i.1)) := by
  unfold subsetEntropyVec Net.gibbsDist
  rw [map_comp_eq]
  rfl

private lemma enc_castSucc_msgIdx (ω : Net.Omega N q D r) (i : Fin N.a) :
    (Net.enc ω (N.msgIdx i).castSucc).val = (ω.1 i).val := by
  simp [Net.enc, Net.msgIdx, Fin.lastCases_castSucc, Fin.addCases_left]

private lemma enc_castSucc_edgeIdx (ω : Net.Omega N q D r) (e : Fin N.b) :
    (Net.enc ω (N.edgeIdx e).castSucc).val = (ω.2.1 e).val := by
  unfold Net.enc Net.edgeIdx
  rw [Fin.lastCases_castSucc, Fin.addCases_right]
  rfl

private lemma enc_last (ω : Net.Omega N q D r) :
    (Net.enc ω (Fin.last (N.a + N.b))).val = ω.2.2.val := by
  simp [Net.enc]

/-- Part 1 of Lemma 1: `h(X) = H(X | S)` is a polymatroid. -/
theorem profile_isPolymatroid (H : N.Heralded q D r) (hq : 0 < q) :
    IsPolymatroid (N.a + N.b) (N.profile H hq) := by
  let P := N.gibbsDist H hq
  have hp : IsPolymatroid (N.a + N.b + 1) (subsetEntropyVec P) :=
    InfoTheory.Known.entropic_isPolymatroid ⟨Net.Kal q D r, P, fun _ => rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold Net.profile
    simp
  · intro X Y hXY
    unfold Net.profile
    have hsub : X.map Fin.castSuccEmb ∪ {Fin.last _} ⊆ Y.map Fin.castSuccEmb ∪ {Fin.last _} :=
      union_subset_union_left (map_subset_map.mpr hXY)
    linarith [hp.2.1 _ _ hsub]
  · intro X Y
    unfold Net.profile
    have hu : (X.map Fin.castSuccEmb ∪ {Fin.last _}) ∪ (Y.map Fin.castSuccEmb ∪ {Fin.last _}) =
        (X ∪ Y).map Fin.castSuccEmb ∪ {Fin.last _} := by
      ext z; simp only [mem_union, mem_map, mem_singleton]
      constructor
      · rintro ((⟨a, ha, rfl⟩ | rfl) | (⟨a, ha, rfl⟩ | rfl))
        · exact Or.inl ⟨a, Or.inl ha, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨a, Or.inr ha, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨a, ha | ha, rfl⟩ | rfl)
        · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
        · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
        · exact Or.inl (Or.inr rfl)
    have hi : (X.map Fin.castSuccEmb ∪ {Fin.last _}) ∩ (Y.map Fin.castSuccEmb ∪ {Fin.last _}) =
        (X ∩ Y).map Fin.castSuccEmb ∪ {Fin.last _} := by
      ext z; simp only [mem_inter, mem_union, mem_map, mem_singleton]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩ | rfl, ⟨b, hb, hba⟩ | hne⟩
        · have hab : a = b := Fin.castSuccEmb.injective hba.symm
          exact Or.inl ⟨a, ⟨ha, hab ▸ hb⟩, rfl⟩
        · exact Or.inr hne
        · exact Or.inr rfl
        · exact Or.inr rfl
      · rintro (⟨a, ⟨ha, hb⟩, rfl⟩ | rfl)
        · exact ⟨Or.inl ⟨a, ha, rfl⟩, Or.inl ⟨a, hb, rfl⟩⟩
        · exact ⟨Or.inr rfl, Or.inr rfl⟩
    have hsm := hp.2.2 (X.map Fin.castSuccEmb ∪ {Fin.last _}) (Y.map Fin.castSuccEmb ∪ {Fin.last _})
    rw [hu, hi] at hsm
    linarith

private lemma ent_last_eq (H : N.Heralded q D r) (hq : 0 < q) :
    subsetEntropyVec (N.gibbsDist H hq) {Fin.last (N.a + N.b)} =
      shannonEntropy ((N.gibbsOmega H hq).map (fun ω => ω.2.2)) := by
  rw [subsetEntropyVec_gibbsDist_eq]
  refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
  constructor
  · intro h
    have h1 := congrArg (fun f => (f ⟨Fin.last (N.a + N.b), mem_singleton_self _⟩).val) h
    simp only [enc_last] at h1
    exact Fin.ext h1
  · intro h
    funext ⟨i, hi⟩
    rw [mem_singleton] at hi; subst hi
    exact Fin.ext (by simp [enc_last, h])

/-- Part 2a of Lemma 1: `h(t_e) ≤ log2 D`. -/
theorem profile_edgeCap (H : N.Heralded q D r) (hq : 0 < q) (e : Fin N.b) :
    N.profile H hq {N.edgeIdx e} ≤ log2 D := by
  have : Nonempty (Fin D) := by
    obtain ⟨ω⟩ := nonempty_of_probDist (N.gibbsOmega H hq)
    exact ⟨ω.2.1 e⟩
  unfold Net.profile
  rw [subsetEntropyVec_gibbsDist_eq, ent_last_eq]
  let S : Finset (Fin (N.a + N.b + 1)) :=
    ({N.edgeIdx e} : Finset (Fin (N.a + N.b))).map Fin.castSuccEmb ∪ {Fin.last _}
  have hker : shannonEntropy ((N.gibbsOmega H hq).map (fun ω => fun i : S => Net.enc ω i.1)) =
      shannonEntropy ((N.gibbsOmega H hq).map (fun ω => (ω.2.1 e, ω.2.2))) := by
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    constructor
    · intro h
      have h1 := congrArg (fun f => (f ⟨(N.edgeIdx e).castSucc, by simp [S]⟩).val) h
      have h2 := congrArg (fun f => (f ⟨Fin.last _, by simp [S]⟩).val) h
      simp only [enc_castSucc_edgeIdx, enc_last] at h1 h2
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro h
      have h1 : ω.2.1 e = ω'.2.1 e := congrArg (fun p => p.1) h
      have h2 : ω.2.2 = ω'.2.2 := congrArg (fun p => p.2) h
      funext ⟨i, hi⟩
      simp only [S, mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply] at hi
      rcases hi with ⟨j, rfl, rfl⟩ | rfl
      · exact Fin.ext (by simp [enc_castSucc_edgeIdx, h1])
      · exact Fin.ext (by simp [enc_last, h2])
  change shannonEntropy ((N.gibbsOmega H hq).map (fun ω => fun i : S => Net.enc ω i.1)) - _ ≤ _
  rw [hker]
  have hle := ent_pair_sub_le (N.gibbsOmega H hq) (fun ω => ω.2.1 e) (fun ω => ω.2.2)
  simpa using hle

/-- Part 2b of Lemma 1: `h(μ_i) ≤ log2 q`. -/
theorem profile_msgCap (H : N.Heralded q D r) (hq : 0 < q) (i : Fin N.a) :
    N.profile H hq {N.msgIdx i} ≤ log2 q := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  unfold Net.profile
  rw [subsetEntropyVec_gibbsDist_eq, ent_last_eq]
  let S : Finset (Fin (N.a + N.b + 1)) :=
    ({N.msgIdx i} : Finset (Fin (N.a + N.b))).map Fin.castSuccEmb ∪ {Fin.last _}
  have hker : shannonEntropy ((N.gibbsOmega H hq).map (fun ω => fun j : S => Net.enc ω j.1)) =
      shannonEntropy ((N.gibbsOmega H hq).map (fun ω => (ω.1 i, ω.2.2))) := by
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    constructor
    · intro h
      have h1 := congrArg (fun f => (f ⟨(N.msgIdx i).castSucc, by simp [S]⟩).val) h
      have h2 := congrArg (fun f => (f ⟨Fin.last _, by simp [S]⟩).val) h
      simp only [enc_castSucc_msgIdx, enc_last] at h1 h2
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro h
      have h1 : ω.1 i = ω'.1 i := congrArg (fun p => p.1) h
      have h2 : ω.2.2 = ω'.2.2 := congrArg (fun p => p.2) h
      funext ⟨j, hj⟩
      simp only [S, mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply] at hj
      rcases hj with ⟨k, rfl, rfl⟩ | rfl
      · exact Fin.ext (by simp [enc_castSucc_msgIdx, h1])
      · exact Fin.ext (by simp [enc_last, h2])
  change shannonEntropy ((N.gibbsOmega H hq).map (fun ω => fun j : S => Net.enc ω j.1)) - _ ≤ _
  rw [hker]
  have hle := ent_pair_sub_le (N.gibbsOmega H hq) (fun ω => ω.1 i) (fun ω => ω.2.2)
  simpa using hle

/-- Part 2c of Lemma 1: `a log2 q - log2 r ≤ h(μ)`. -/
theorem profile_msgJoint (H : N.Heralded q D r) (hq : 0 < q) :
    (N.a : ℝ) * log2 q - log2 r ≤ N.profile H hq N.allMsgs := by
  have hr : 0 < r := by
    obtain ⟨ω⟩ := nonempty_of_probDist (N.gibbsOmega H hq)
    exact Fin.pos ω.2.2
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  unfold Net.profile
  rw [subsetEntropyVec_gibbsDist_eq, ent_last_eq]
  let S : Finset (Fin (N.a + N.b + 1)) :=
    N.allMsgs.map Fin.castSuccEmb ∪ {Fin.last _}
  -- H(allMsgs, S) ≥ H(μ)
  have hge : shannonEntropy ((N.gibbsOmega H hq).map (fun ω => ω.1)) ≤
      shannonEntropy ((N.gibbsOmega H hq).map (fun ω => fun j : S => Net.enc ω j.1)) := by
    refine ent_le_of_det _ _ _ fun ω ω' _ _ h => ?_
    funext i
    have hmem : (N.msgIdx i).castSucc ∈ S :=
      mem_union_left _ (mem_map.2 ⟨N.msgIdx i, mem_image_of_mem _ (mem_univ i), rfl⟩)
    have h1 := congrArg (fun f => (f ⟨(N.msgIdx i).castSucc, hmem⟩).val) h
    simp only [enc_castSucc_msgIdx] at h1
    exact Fin.ext h1
  -- H(μ) = a * log2 q because the message marginal is uniform
  have hunif : shannonEntropy ((N.gibbsOmega H hq).map (fun ω => ω.1)) = (N.a : ℝ) * log2 q := by
    have hconst : shannonEntropy ((N.gibbsOmega H hq).map (fun ω => ω.1)) =
        log2 ((univ : Finset (Fin N.a → Fin q)).card : ℝ) := by
      refine ent_of_const_on _ univ (1 / (q : ℝ) ^ N.a) (fun m _ => ?_) (fun m hm => absurd (mem_univ m) hm)
      rw [map_pmf]
      calc _ = (∑ ω : Net.Omega N q D r, if ω.1 = m then Net.weight H ω else 0) / (q : ℝ) ^ N.a := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs
            · rfl
            · exact (zero_div _).symm
        _ = 1 / (q : ℝ) ^ N.a := by
            congr 1
            rw [Fintype.sum_prod_type, Fintype.sum_eq_single m]
            · rw [Fintype.sum_prod_type]
              simp only [↓reduceIte]
              rw [← Net.demand_restrictMsg (N := N) m, H.eq]; rfl
            · intro m' hm'
              exact Finset.sum_eq_zero fun _ _ => if_neg hm'
    rw [hconst, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    unfold log2
    rw [Real.log_pow, mul_div_assoc]
  -- H(S) ≤ log2 r
  have hS : shannonEntropy ((N.gibbsOmega H hq).map (fun ω => ω.2.2)) ≤ log2 r := by
    have := shannonEntropy_le_log2_card ((N.gibbsOmega H hq).map (fun ω => ω.2.2))
    simpa using this
  change _ ≤ shannonEntropy ((N.gibbsOmega H hq).map (fun ω => fun j : S => Net.enc ω j.1)) - _
  linarith

/-- Part 3 of Lemma 1: Markov equality across every vertex bipartition `V₁`. -/
theorem profile_markov (H : N.Heralded q D r) (hq : 0 < q)
    (hcov : ∀ i, (N.sees i).Nonempty) (V₁ : Finset (Fin N.nv)) :
    N.profile H hq (N.sideSet V₁ ∪ N.cutSet V₁) + N.profile H hq (N.sideSet V₁ᶜ ∪ N.cutSet V₁) =
      N.profile H hq univ + N.profile H hq (N.cutSet V₁) := by
  classical
  let P := N.gibbsOmega H hq
  -- Crossing messages: seen in both V₁ and V₁ᶜ
  let Cross := {i : Fin N.a // (∃ v ∈ V₁, v ∈ N.sees i) ∧ (∃ v ∉ V₁, v ∈ N.sees i)}
  let Only1 := {i : Fin N.a // (∃ v ∈ V₁, v ∈ N.sees i) ∧ ¬ (∃ v ∉ V₁, v ∈ N.sees i)}
  let Only2 := {i : Fin N.a // ¬ (∃ v ∈ V₁, v ∈ N.sees i)}
  let CutE := {e : Fin N.b // ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁)}
  let In1E := {e : Fin N.b // N.src e ∈ V₁ ∧ N.dst e ∈ V₁}
  let In2E := {e : Fin N.b // N.src e ∉ V₁ ∧ N.dst e ∉ V₁}
  -- Coordinate projections
  let fX : Net.Omega N q D r → (Only1 → Fin q) × (In1E → Fin D) :=
    fun ω => (fun i => ω.1 i.1, fun e => ω.2.1 e.1)
  let fY : Net.Omega N q D r → (Only2 → Fin q) × (In2E → Fin D) :=
    fun ω => (fun i => ω.1 i.1, fun e => ω.2.1 e.1)
  let fZ : Net.Omega N q D r → (CutE → Fin D) × (Cross → Fin q) × Fin r :=
    fun ω => (fun e => ω.2.1 e.1, fun i => ω.1 i.1, ω.2.2)
  let fCutS : Net.Omega N q D r → (CutE → Fin D) × Fin r :=
    fun ω => (fun e => ω.2.1 e.1, ω.2.2)
  -- Step A: (Z, S) determines Cross on the support of P (hybrid splicing)
  have hdetW : Determines P fCutS fZ := by
    intro ω ω' hω hω' heq
    have heqE : ∀ e : CutE, ω.2.1 e.1 = ω'.2.1 e.1 := fun e => congrFun (congrArg (fun p => p.1) heq) e
    have heqS : ω.2.2 = ω'.2.2 := congrArg (fun p => p.2) heq
    -- Positive weight of every local factor in ω and ω'
    have hpos : ∀ v, 0 < H.M v (N.restrictMsg ω.1 v) (N.localIn ω.2.1 v) ω.2.2 := by
      intro v
      rcases (H.nonneg v (N.restrictMsg ω.1 v) (N.localIn ω.2.1 v) ω.2.2).eq_or_lt with h0 | hlt
      · exfalso; apply hω
        simp only [P, Net.gibbsOmega, Net.weight]
        rw [Finset.prod_eq_zero (mem_univ v) h0.symm, zero_div]
      · exact hlt
    have hpos' : ∀ v, 0 < H.M v (N.restrictMsg ω'.1 v) (N.localIn ω'.2.1 v) ω'.2.2 := by
      intro v
      rcases (H.nonneg v (N.restrictMsg ω'.1 v) (N.localIn ω'.2.1 v) ω'.2.2).eq_or_lt with h0 | hlt
      · exfalso; apply hω'
        simp only [P, Net.gibbsOmega, Net.weight]
        rw [Finset.prod_eq_zero (mem_univ v) h0.symm, zero_div]
      · exact hlt
    -- Hybrid wires and hybrid outputs
    let t'' : Fin N.b → Fin D := fun e =>
      if N.src e ∈ V₁ ∨ N.dst e ∈ V₁ then ω.2.1 e else ω'.2.1 e
    let x'' : ∀ v, N.Out q v := fun v =>
      if v ∈ V₁ then N.restrictMsg ω.1 v else N.restrictMsg ω'.1 v
    have hprod_pos : 0 < ∏ v, H.M v (x'' v) (N.localIn t'' v) ω.2.2 := by
      refine Finset.prod_pos fun v _ => ?_
      by_cases hv : v ∈ V₁
      · have hloc : N.localIn t'' v = N.localIn ω.2.1 v := by
          funext ⟨e, he⟩
          have h1 : N.src e ∈ V₁ ∨ N.dst e ∈ V₁ := by rcases he with rfl | rfl <;> simp [hv]
          simp [Net.localIn, t'', h1]
        simp only [x'', hv, ↓reduceIte, hloc]
        exact hpos v
      · have hloc : N.localIn t'' v = N.localIn ω'.2.1 v := by
          funext ⟨e, he⟩
          simp only [Net.localIn, t'']
          by_cases h1 : N.src e ∈ V₁ ∨ N.dst e ∈ V₁
          · rw [if_pos h1]
            have hcut : ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁) := by
              rcases he with rfl | rfl <;> tauto
            exact heqE ⟨e, hcut⟩
          · rw [if_neg h1]
        simp only [x'', hv, ↓reduceIte, hloc, heqS]
        exact hpos' v
    have hdem_pos : 0 < N.demand q x'' := by
      rw [H.eq x'']
      have h1 : ∏ v, H.M v (x'' v) (N.localIn t'' v) ω.2.2 ≤
          ∑ s : Fin r, ∏ v, H.M v (x'' v) (N.localIn t'' v) s :=
        Finset.single_le_sum (f := fun s : Fin r => ∏ v, H.M v (x'' v) (N.localIn t'' v) s)
          (fun s _ => Finset.prod_nonneg fun v _ => H.nonneg _ _ _ _) (mem_univ ω.2.2)
      have h2 : ∑ s : Fin r, ∏ v, H.M v (x'' v) (N.localIn t'' v) s ≤
          ∑ t : Fin N.b → Fin D, ∑ s : Fin r, ∏ v, H.M v (x'' v) (N.localIn t v) s :=
        Finset.single_le_sum (f := fun t : Fin N.b → Fin D => ∑ s : Fin r, ∏ v, H.M v (x'' v) (N.localIn t v) s)
          (fun t _ => Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun v _ => H.nonneg _ _ _ _)
          (mem_univ t'')
      linarith
    have hcons : N.Consistent q x'' := by
      by_contra hnc
      simp only [Net.demand, hnc, ↓reduceIte] at hdem_pos
      linarith
    obtain ⟨m'', hm''⟩ := hcons
    refine Prod.ext (congrArg (fun p => p.1) heq) (Prod.ext ?_ heqS)
    funext ⟨i, ⟨v₁, hv₁, hi₁⟩, ⟨v₂, hv₂, hi₂⟩⟩
    have h1 := hm'' v₁ ⟨i, hi₁⟩
    have h2 := hm'' v₂ ⟨i, hi₂⟩
    simp only [x'', hv₁, hv₂, ↓reduceIte, Net.restrictMsg] at h1 h2
    exact h1.trans h2.symm
  have hZ_eq : shannonEntropy (P.map fZ) = shannonEntropy (P.map fCutS) :=
    ent_eq_of_det P fZ fCutS
      (fun ω ω' _ _ h => Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.2) h)) hdetW
  -- Step B: factorization of P across (fX, fY, fZ)
  have hCI : shannonEntropy (P.map fun ω => (fX ω, fZ ω)) +
      shannonEntropy (P.map fun ω => (fY ω, fZ ω)) =
      shannonEntropy (P.map fun ω => (fX ω, fY ω, fZ ω)) + shannonEntropy (P.map fZ) := by
    let F : Net.Omega N q D r → ℝ := fun ω =>
      (∏ v ∈ V₁, H.M v (N.restrictMsg ω.1 v) (N.localIn ω.2.1 v) ω.2.2) / (q : ℝ) ^ N.a
    let G : Net.Omega N q D r → ℝ := fun ω =>
      ∏ v ∈ V₁ᶜ, H.M v (N.restrictMsg ω.1 v) (N.localIn ω.2.1 v) ω.2.2
    refine ent_CI_of_rect P fX fY fZ ?_ ?_ F G ?_ ?_ ?_
    · -- hinj
      intro ω ω' hx hy hz
      have hm : ω.1 = ω'.1 := by
        funext i
        by_cases h1 : ∃ v ∈ V₁, v ∈ N.sees i
        · by_cases h2 : ∃ v ∉ V₁, v ∈ N.sees i
          · exact congrFun (congrArg (Prod.fst ∘ Prod.snd) hz) ⟨i, h1, h2⟩
          · exact congrFun (congrArg Prod.fst hx) ⟨i, h1, h2⟩
        · exact congrFun (congrArg Prod.fst hy) ⟨i, h1⟩
      have ht : ω.2.1 = ω'.2.1 := by
        funext e
        by_cases hs : N.src e ∈ V₁ <;> by_cases hd : N.dst e ∈ V₁
        · exact congrFun (congrArg Prod.snd hx) ⟨e, hs, hd⟩
        · exact congrFun (congrArg Prod.fst hz) ⟨e, by tauto⟩
        · exact congrFun (congrArg Prod.fst hz) ⟨e, by tauto⟩
        · exact congrFun (congrArg Prod.snd hy) ⟨e, hs, hd⟩
      have hss : ω.2.2 = ω'.2.2 := congrArg (fun p => p.2.2) hz
      exact Prod.ext hm (Prod.ext ht hss)
    · -- hrect
      intro ω₁ ω₂
      let m : Fin N.a → Fin q := fun i =>
        if ∃ v ∈ V₁, v ∈ N.sees i then ω₁.1 i else ω₂.1 i
      let t : Fin N.b → Fin D := fun e =>
        if N.src e ∈ V₁ ∨ N.dst e ∈ V₁ then ω₁.2.1 e else ω₂.2.1 e
      refine ⟨(m, t, ω₁.2.2), ?_, ?_, ?_⟩
      · refine Prod.ext (funext fun ⟨i, h1, _⟩ => by simp [fX, m, h1])
          (funext fun ⟨e, hs, _⟩ => by simp [fX, t, hs])
      · refine Prod.ext (funext fun ⟨i, h1⟩ => by simp [fY, m, h1])
          (funext fun ⟨e, hs, hd⟩ => by simp [fY, t, hs, hd])
      · refine Prod.ext (funext fun ⟨e, hcut⟩ => ?_) (Prod.ext (funext fun ⟨i, h1, _⟩ => by simp [fZ, m, h1]) rfl)
        have : N.src e ∈ V₁ ∨ N.dst e ∈ V₁ := by tauto
        simp [fZ, t, this]
    · -- hFG
      intro ω
      simp only [P, Net.gibbsOmega, Net.weight, F, G]
      rw [div_mul_eq_mul_div, Finset.prod_mul_prod_compl]
    · -- hF depends only on (fX, fZ)
      intro ω ω' hx hz
      simp only [F]
      congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      have hm : N.restrictMsg ω.1 v = N.restrictMsg ω'.1 v := by
        funext ⟨i, hi⟩
        simp only [Net.restrictMsg]
        by_cases h2 : ∃ w ∉ V₁, w ∈ N.sees i
        · exact congrFun (congrArg (Prod.fst ∘ Prod.snd) hz) ⟨i, ⟨v, hv, hi⟩, h2⟩
        · exact congrFun (congrArg Prod.fst hx) ⟨i, ⟨v, hv, hi⟩, h2⟩
      have ht : N.localIn ω.2.1 v = N.localIn ω'.2.1 v := by
        funext ⟨e, he⟩
        simp only [Net.localIn]
        by_cases hcut : ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁)
        · exact congrFun (congrArg Prod.fst hz) ⟨e, hcut⟩
        · have hboth : N.src e ∈ V₁ ∧ N.dst e ∈ V₁ := by rcases he with rfl | rfl <;> tauto
          exact congrFun (congrArg Prod.snd hx) ⟨e, hboth⟩
      have hs : ω.2.2 = ω'.2.2 := congrArg (fun p => p.2.2) hz
      rw [hm, ht, hs]
    · -- hG depends only on (fY, fZ)
      intro ω ω' hy hz
      simp only [G]
      refine Finset.prod_congr rfl fun v hv => ?_
      have hv' : v ∉ V₁ := mem_compl.1 hv
      have hm : N.restrictMsg ω.1 v = N.restrictMsg ω'.1 v := by
        funext ⟨i, hi⟩
        simp only [Net.restrictMsg]
        by_cases h1 : ∃ w ∈ V₁, w ∈ N.sees i
        · exact congrFun (congrArg (Prod.fst ∘ Prod.snd) hz) ⟨i, h1, ⟨v, hv', hi⟩⟩
        · exact congrFun (congrArg Prod.fst hy) ⟨i, h1⟩
      have ht : N.localIn ω.2.1 v = N.localIn ω'.2.1 v := by
        funext ⟨e, he⟩
        simp only [Net.localIn]
        by_cases hcut : ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁)
        · exact congrFun (congrArg Prod.fst hz) ⟨e, hcut⟩
        · have hboth : N.src e ∉ V₁ ∧ N.dst e ∉ V₁ := by rcases he with rfl | rfl <;> tauto
          exact congrFun (congrArg Prod.snd hy) ⟨e, hboth⟩
      have hs : ω.2.2 = ω'.2.2 := congrArg (fun p => p.2.2) hz
      rw [hm, ht, hs]
  -- Step C: match each entropy term with subsetEntropyVec of gibbsDist
  have eXZ : subsetEntropyVec (N.gibbsDist H hq) ((N.sideSet V₁ ∪ N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _}) =
      shannonEntropy (P.map fun ω => (fX ω, fZ ω)) := by
    rw [subsetEntropyVec_gibbsDist_eq]
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    constructor
    · intro h
      have hS : ω.2.2 = ω'.2.2 := Fin.ext (by
        have := congrArg (fun f => (f ⟨Fin.last _, by simp⟩).val) h
        simpa [enc_last] using this)
      have hM : ∀ i, (∃ v ∈ V₁, v ∈ N.sees i) → ω.1 i = ω'.1 i := fun i hi => Fin.ext (by
        have hmem : (N.msgIdx i).castSucc ∈ (N.sideSet V₁ ∪ N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _} := by
          simp only [mem_union, mem_map, Fin.castSuccEmb_apply, Net.sideSet, mem_image, mem_filter, mem_univ, true_and]
          exact Or.inl ⟨N.msgIdx i, Or.inl (Or.inl ⟨i, hi, rfl⟩), rfl⟩
        have := congrArg (fun f => (f ⟨_, hmem⟩).val) h
        simpa [enc_castSucc_msgIdx] using this)
      have hE1 : ∀ e, N.src e ∈ V₁ ∧ N.dst e ∈ V₁ → ω.2.1 e = ω'.2.1 e := fun e he => Fin.ext (by
        have hmem : (N.edgeIdx e).castSucc ∈ (N.sideSet V₁ ∪ N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _} := by
          simp only [mem_union, mem_map, Fin.castSuccEmb_apply, Net.sideSet, mem_image, mem_filter, mem_univ, true_and]
          exact Or.inl ⟨N.edgeIdx e, Or.inl (Or.inr ⟨e, he, rfl⟩), rfl⟩
        have := congrArg (fun f => (f ⟨_, hmem⟩).val) h
        simpa [enc_castSucc_edgeIdx] using this)
      have hEC : ∀ e, ¬(N.src e ∈ V₁ ↔ N.dst e ∈ V₁) → ω.2.1 e = ω'.2.1 e := fun e he => Fin.ext (by
        have hmem : (N.edgeIdx e).castSucc ∈ (N.sideSet V₁ ∪ N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _} := by
          simp only [mem_union, mem_map, Fin.castSuccEmb_apply, Net.cutSet, mem_image, mem_filter, mem_univ, true_and]
          exact Or.inl ⟨N.edgeIdx e, Or.inr ⟨e, he, rfl⟩, rfl⟩
        have := congrArg (fun f => (f ⟨_, hmem⟩).val) h
        simpa [enc_castSucc_edgeIdx] using this)
      exact Prod.ext (Prod.ext (funext fun i => hM i.1 i.2.1) (funext fun e => hE1 e.1 e.2))
        (Prod.ext (funext fun e => hEC e.1 e.2) (Prod.ext (funext fun i => hM i.1 i.2.1) hS))
    · intro h
      have hS : ω.2.2 = ω'.2.2 := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h
      funext ⟨k, hk⟩
      simp only [mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply] at hk
      rcases hk with ⟨j, hj, rfl⟩ | rfl
      · simp only [mem_union, Net.sideSet, Net.cutSet, mem_image, mem_filter, mem_univ, true_and] at hj
        rcases hj with (⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
        · have hm : ω.1 i = ω'.1 i := by
            by_cases h2 : ∃ v ∉ V₁, v ∈ N.sees i
            · exact congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h) ⟨i, hi, h2⟩
            · exact congrFun (congrArg (Prod.fst ∘ Prod.fst) h) ⟨i, hi, h2⟩
          exact Fin.ext (by simp [enc_castSucc_msgIdx, hm])
        · have ht : ω.2.1 e = ω'.2.1 e := congrFun (congrArg (Prod.snd ∘ Prod.fst) h) ⟨e, he⟩
          exact Fin.ext (by simp [enc_castSucc_edgeIdx, ht])
        · have ht : ω.2.1 e = ω'.2.1 e := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) ⟨e, he⟩
          exact Fin.ext (by simp [enc_castSucc_edgeIdx, ht])
      · exact Fin.ext (by simp [enc_last, hS])
  have eYZ : subsetEntropyVec (N.gibbsDist H hq) ((N.sideSet V₁ᶜ ∪ N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _}) =
      shannonEntropy (P.map fun ω => (fY ω, fZ ω)) := by
    rw [subsetEntropyVec_gibbsDist_eq]
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    constructor
    · intro h
      have hS : ω.2.2 = ω'.2.2 := Fin.ext (by
        have := congrArg (fun f => (f ⟨Fin.last _, by simp⟩).val) h
        simpa [enc_last] using this)
      have hM : ∀ i, (∃ v ∉ V₁, v ∈ N.sees i) → ω.1 i = ω'.1 i := fun i hi => Fin.ext (by
        have hmem : (N.msgIdx i).castSucc ∈ (N.sideSet V₁ᶜ ∪ N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _} := by
          simp only [mem_union, mem_map, Fin.castSuccEmb_apply, Net.sideSet, mem_image, mem_filter, mem_univ, true_and, mem_compl]
          exact Or.inl ⟨N.msgIdx i, Or.inl (Or.inl ⟨i, hi, rfl⟩), rfl⟩
        have := congrArg (fun f => (f ⟨_, hmem⟩).val) h
        simpa [enc_castSucc_msgIdx] using this)
      have hE2 : ∀ e, N.src e ∉ V₁ ∧ N.dst e ∉ V₁ → ω.2.1 e = ω'.2.1 e := fun e he => Fin.ext (by
        have hmem : (N.edgeIdx e).castSucc ∈ (N.sideSet V₁ᶜ ∪ N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _} := by
          simp only [mem_union, mem_map, Fin.castSuccEmb_apply, Net.sideSet, mem_image, mem_filter, mem_univ, true_and, mem_compl]
          exact Or.inl ⟨N.edgeIdx e, Or.inl (Or.inr ⟨e, he, rfl⟩), rfl⟩
        have := congrArg (fun f => (f ⟨_, hmem⟩).val) h
        simpa [enc_castSucc_edgeIdx] using this)
      have hEC : ∀ e, ¬(N.src e ∈ V₁ ↔ N.dst e ∈ V₁) → ω.2.1 e = ω'.2.1 e := fun e he => Fin.ext (by
        have hmem : (N.edgeIdx e).castSucc ∈ (N.sideSet V₁ᶜ ∪ N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _} := by
          simp only [mem_union, mem_map, Fin.castSuccEmb_apply, Net.cutSet, mem_image, mem_filter, mem_univ, true_and]
          exact Or.inl ⟨N.edgeIdx e, Or.inr ⟨e, he, rfl⟩, rfl⟩
        have := congrArg (fun f => (f ⟨_, hmem⟩).val) h
        simpa [enc_castSucc_edgeIdx] using this)
      refine Prod.ext (Prod.ext (funext fun ⟨i, hi⟩ => hM i ?_) (funext fun e => hE2 e.1 e.2))
        (Prod.ext (funext fun e => hEC e.1 e.2) (Prod.ext (funext fun i => hM i.1 i.2.2) hS))
      obtain ⟨v, hv⟩ := hcov i
      exact ⟨v, fun hv1 => hi ⟨v, hv1, hv⟩, hv⟩
    · intro h
      have hS : ω.2.2 = ω'.2.2 := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h
      funext ⟨k, hk⟩
      simp only [mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply] at hk
      rcases hk with ⟨j, hj, rfl⟩ | rfl
      · simp only [mem_union, Net.sideSet, Net.cutSet, mem_image, mem_filter, mem_univ, true_and, mem_compl] at hj
        rcases hj with (⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
        · have hm : ω.1 i = ω'.1 i := by
            by_cases h1 : ∃ v ∈ V₁, v ∈ N.sees i
            · exact congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h) ⟨i, h1, hi⟩
            · exact congrFun (congrArg (Prod.fst ∘ Prod.fst) h) ⟨i, h1⟩
          exact Fin.ext (by simp [enc_castSucc_msgIdx, hm])
        · have ht : ω.2.1 e = ω'.2.1 e := congrFun (congrArg (Prod.snd ∘ Prod.fst) h) ⟨e, he⟩
          exact Fin.ext (by simp [enc_castSucc_edgeIdx, ht])
        · have ht : ω.2.1 e = ω'.2.1 e := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) ⟨e, he⟩
          exact Fin.ext (by simp [enc_castSucc_edgeIdx, ht])
      · exact Fin.ext (by simp [enc_last, hS])
  have eAll : subsetEntropyVec (N.gibbsDist H hq) ((univ : Finset (Fin (N.a + N.b))).map Fin.castSuccEmb ∪ {Fin.last _}) =
      shannonEntropy (P.map fun ω => (fX ω, fY ω, fZ ω)) := by
    rw [subsetEntropyVec_gibbsDist_eq]
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    constructor
    · intro h
      have hm : ω.1 = ω'.1 := funext fun i => Fin.ext (by
        have := congrArg (fun f => (f ⟨(N.msgIdx i).castSucc, by simp⟩).val) h
        simpa [enc_castSucc_msgIdx] using this)
      have ht : ω.2.1 = ω'.2.1 := funext fun e => Fin.ext (by
        have := congrArg (fun f => (f ⟨(N.edgeIdx e).castSucc, by simp⟩).val) h
        simpa [enc_castSucc_edgeIdx] using this)
      have hS : ω.2.2 = ω'.2.2 := Fin.ext (by
        have := congrArg (fun f => (f ⟨Fin.last _, by simp⟩).val) h
        simpa [enc_last] using this)
      have hω : ω = ω' := Prod.ext hm (Prod.ext ht hS)
      rw [hω]
    · intro h
      have hm : ω.1 = ω'.1 := funext fun i => by
        by_cases h1 : ∃ v ∈ V₁, v ∈ N.sees i
        · by_cases h2 : ∃ v ∉ V₁, v ∈ N.sees i
          · exact congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h) ⟨i, h1, h2⟩
          · exact congrFun (congrArg (Prod.fst ∘ Prod.fst) h) ⟨i, h1, h2⟩
        · exact congrFun (congrArg (Prod.fst ∘ Prod.fst ∘ Prod.snd) h) ⟨i, h1⟩
      have ht : ω.2.1 = ω'.2.1 := funext fun e => by
        by_cases hs : N.src e ∈ V₁ <;> by_cases hd : N.dst e ∈ V₁
        · exact congrFun (congrArg (Prod.snd ∘ Prod.fst) h) ⟨e, hs, hd⟩
        · exact congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h) ⟨e, by tauto⟩
        · exact congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h) ⟨e, by tauto⟩
        · exact congrFun (congrArg (Prod.snd ∘ Prod.fst ∘ Prod.snd) h) ⟨e, hs, hd⟩
      have hS : ω.2.2 = ω'.2.2 := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
      have hω : ω = ω' := Prod.ext hm (Prod.ext ht hS)
      rw [hω]
  have eCut : subsetEntropyVec (N.gibbsDist H hq) ((N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _}) =
      shannonEntropy (P.map fCutS) := by
    rw [subsetEntropyVec_gibbsDist_eq]
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    constructor
    · intro h
      have hS : ω.2.2 = ω'.2.2 := Fin.ext (by
        have := congrArg (fun f => (f ⟨Fin.last _, by simp⟩).val) h
        simpa [enc_last] using this)
      have hEC : ∀ e, ¬(N.src e ∈ V₁ ↔ N.dst e ∈ V₁) → ω.2.1 e = ω'.2.1 e := fun e he => Fin.ext (by
        have hmem : (N.edgeIdx e).castSucc ∈ (N.cutSet V₁).map Fin.castSuccEmb ∪ {Fin.last _} := by
          simp only [mem_union, mem_map, Fin.castSuccEmb_apply, Net.cutSet, mem_image, mem_filter, mem_univ, true_and]
          exact Or.inl ⟨N.edgeIdx e, ⟨e, he, rfl⟩, rfl⟩
        have := congrArg (fun f => (f ⟨_, hmem⟩).val) h
        simpa [enc_castSucc_edgeIdx] using this)
      exact Prod.ext (funext fun e => hEC e.1 e.2) hS
    · intro h
      have hS : ω.2.2 = ω'.2.2 := congrArg (fun p => p.2) h
      funext ⟨k, hk⟩
      simp only [mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply] at hk
      rcases hk with ⟨j, hj, rfl⟩ | rfl
      · simp only [Net.cutSet, mem_image, mem_filter, mem_univ, true_and] at hj
        obtain ⟨e, he, rfl⟩ := hj
        have ht : ω.2.1 e = ω'.2.1 e := congrFun (congrArg Prod.fst h) ⟨e, he⟩
        exact Fin.ext (by simp [enc_castSucc_edgeIdx, ht])
      · exact Fin.ext (by simp [enc_last, hS])
  unfold Net.profile
  rw [eXZ, eYZ, eAll, eCut, ← hZ_eq]
  linarith

/-- **Lemma 1 (Gibbs–Markov principle).** The catalyst-conditional entropy profile of any heralded
restriction on a network with nonempty message supports satisfies `ProfileProps`. -/
theorem gibbs_profileProps (H : N.Heralded q D r) (hq : 0 < q)
    (hcov : ∀ i, (N.sees i).Nonempty) :
    N.ProfileProps q D r (N.profile H hq) where
  poly := profile_isPolymatroid H hq
  edgeCap := profile_edgeCap H hq
  msgCap := profile_msgCap H hq
  msgJoint := profile_msgJoint H hq
  markov := profile_markov H hq hcov

end GibbsMarkov

end InfoTheory.PaperProofs.HeraldedNetworkCoding.Gibbs
