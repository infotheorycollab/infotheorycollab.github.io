import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SymmetricIdentity
import Mathlib.Topology.Order.Compact
import Lean.Util.CollectAxioms

/-! Pair averaging proves the needed elementary symmetric maximum on
the closed simplex. -/

open Finset Set

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

variable {α : Type*} [DecidableEq α]

theorem elementary_continuous (s : Finset α) (r : ℕ) :
    Continuous (elementary s r : (α → ℝ) → ℝ) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun a _ => continuous_apply a

theorem elementary_nonneg (s : Finset α) (r : ℕ) (f : α → ℝ) (h : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ elementary s r f :=
  Finset.sum_nonneg fun _ ht => Finset.prod_nonneg fun a ha => h a ((Finset.mem_powersetCard.mp ht).1 ha)

theorem elementary_const_eval (s : Finset α) (r : ℕ) (t : ℝ) :
    elementary s r (fun _ => t) = (s.card.choose r : ℝ)*t^r := by
  unfold elementary
  simp only [Finset.prod_const]
  have he (v : Finset α) (hv : v ∈ s.powersetCard r) : t^v.card = t^r :=
    congrArg _ (Finset.mem_powersetCard.mp hv).2
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]

private theorem elementary_congr (s : Finset α) (r : ℕ) {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : elementary s r f = elementary s r g :=
  Finset.sum_congr rfl fun _ ht => Finset.prod_congr rfl fun a ha => h a ((Finset.mem_powersetCard.mp ht).1 ha)

private theorem elementary_insert {a : α} {s : Finset α} (ha : a ∉ s) (r : ℕ) (f : α → ℝ) :
    elementary (insert a s) (r+1) f = elementary s (r+1) f+f a*elementary s r f := by
  classical
  have hdis : Disjoint (s.powersetCard (r+1)) ((s.powersetCard r).image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hi
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (fun t : Finset α => insert a t)
      ((s.powersetCard r : Finset (Finset α)) : Set (Finset α)) := by
    intro t ht u hu h
    have ht' : a ∉ t := fun hh => ha ((Finset.mem_powersetCard.mp ht).1 hh)
    have hu' : a ∉ u := fun hh => ha ((Finset.mem_powersetCard.mp hu).1 hh)
    simpa only [Finset.erase_insert ht',Finset.erase_insert hu'] using congrArg (fun z : Finset α => z.erase a) h
  unfold elementary
  rw [Finset.powersetCard_succ_insert ha,Finset.sum_union hdis,Finset.sum_image hinj,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun t ht => Finset.prod_insert (fun h => ha ((Finset.mem_powersetCard.mp ht).1 h))

private theorem elementary_average_pair {a b : α} {s : Finset α}
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) (j : ℕ) (f g : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ c ∈ s, g c = f c)
    (hga : g a = (f a+f b)/2) (hgb : g b = (f a+f b)/2) :
    elementary (insert a (insert b s)) (j+2) f ≤ elementary (insert a (insert b s)) (j+2) g := by
  have ha' : a ∉ insert b s := by simp [ha,hab]
  have hform (h : α → ℝ) :
      elementary (insert a (insert b s)) (j+2) h =
        elementary s (j+2) h + (h a+h b)*elementary s (j+1) h + h a*h b*elementary s j h := by
    rw [elementary_insert ha',elementary_insert hb,elementary_insert hb]
    ring
  rw [hform,hform,elementary_congr s (j+2) hg,elementary_congr s (j+1) hg,
    elementary_congr s j hg,hga,hgb]
  have hprod := mul_nonneg (sq_nonneg (f a-f b)) (elementary_nonneg s j f (fun i _ => hf i))
  nlinarith only [hprod]

/-- An elementary symmetric polynomial of degree at least two attains its
maximum on the probability simplex at the uniform vector. -/
theorem elementary_simplex_maximum [Fintype α] [Nonempty α] (j : ℕ)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hsum : ∑ a, f a = 1) :
    elementary Finset.univ (j+2) f ≤
      (Nat.choose (Fintype.card α) (j+2) : ℝ) / (Fintype.card α : ℝ)^(j+2) := by
  classical
  let S : Set (α → ℝ) := Set.Icc 0 1 ∩ {g | ∑ a, g a = 1}
  let E := elementary (Finset.univ : Finset α) (j+2)
  have hfS : f ∈ S := by
    refine ⟨⟨hf,fun a => ?_⟩,hsum⟩
    change f a ≤ (1:ℝ)
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ a)
  have hSc : IsCompact S := by
    apply isCompact_Icc.inter_right
    exact isClosed_singleton.preimage (continuous_finsetSum _ fun i _ => continuous_apply i)
  obtain ⟨x,hx,hmax⟩ := hSc.exists_isMaxOn ⟨f,hfS⟩ (elementary_continuous _ _).continuousOn
  let S' : Set (α → ℝ) := S ∩ {g | E g = E x}
  let Q (g : α → ℝ) := ∑ a, (g a)^2
  have hS' : IsCompact S' := hSc.inter_right
    (isClosed_singleton.preimage (elementary_continuous _ _))
  have hQc : Continuous Q := continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).pow 2
  obtain ⟨g,hg,hmin⟩ := hS'.exists_isMinOn ⟨x,hx,rfl⟩ hQc.continuousOn
  have hg0 (i : α) : 0 ≤ g i := hg.1.1.1 i
  have hg1 (i : α) : g i ≤ 1 := hg.1.1.2 i
  have hgS : ∑ a, g a = 1 := hg.1.2
  have hgconst (a b : α) : g a = g b := by
    by_contra hab
    have hab' : a ≠ b := fun h => hab (congrArg g h)
    let R := (Finset.univ.erase a).erase b
    let u := (g a+g b)/2
    let g' (i : α) := if i = a ∨ i = b then u else g i
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab'.symm,Finset.mem_univ b⟩
    have hRa : a ∉ R := by simp [R]
    have hRb : b ∉ R := Finset.notMem_erase _ _
    have hR : insert a (insert b R) = Finset.univ := by
      dsimp only [R]
      rw [Finset.insert_erase hb, Finset.insert_erase (Finset.mem_univ a)]
    have hag' : g' a = u := by simp [g']
    have hbg' : g' b = u := by simp [g']
    have hR' (i : α) (hi : i ∈ R) : g' i = g i := by
      have hii := (Finset.mem_erase.mp hi)
      simp [g',hii.1,(Finset.mem_erase.mp hii.2).1]
    have hsum' (p : ℝ → ℝ) :
        (∑ i, p (g' i))-(∑ i, p (g i)) = p u+p u-p (g a)-p (g b) := by
      rw [← hR,Finset.sum_insert (by simp [hab',hRa]),Finset.sum_insert hRb,
        Finset.sum_insert (by simp [hab',hRa]),Finset.sum_insert hRb,hag',hbg']
      have h' : (∑ i ∈ R, p (g' i)) = ∑ i ∈ R, p (g i) :=
        Finset.sum_congr rfl fun i hi => congrArg p (hR' i hi)
      rw [h']
      ring
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [hg0 a,hg0 b]
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [hg1 a,hg1 b]
    have hg'S : g' ∈ S := by
      refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
      · change 0 ≤ g' i
        dsimp only [g']
        split <;> first | exact hu0 | exact hg0 i
      · change g' i ≤ 1
        dsimp only [g']
        split <;> first | exact hu1 | exact hg1 i
      · have h := hsum' id
        simp only [id_eq,hgS] at h
        dsimp [u] at h
        change ∑ i, g' i = 1
        linarith only [h]
    have hmono : E g ≤ E g' := by
      change elementary Finset.univ (j+2) g ≤ elementary Finset.univ (j+2) g'
      rw [← hR]
      exact elementary_average_pair hRa hRb hab' j g g' hg0 hR' hag' hbg'
    have hg' : g' ∈ S' := ⟨hg'S,le_antisymm ((isMaxOn_iff.mp hmax) g' hg'S) (hg.2 ▸ hmono)⟩
    have hq : Q g ≤ Q g' := (isMinOn_iff.mp hmin) g' hg'
    have hd := hsum' (fun r => r^2)
    change Q g'-Q g = u^2+u^2-(g a)^2-(g b)^2 at hd
    dsimp [u] at hd
    nlinarith only [hq,hd,sq_pos_of_ne_zero (sub_ne_zero.mpr hab)]
  have hgp (a : α) : g a = 1/(Fintype.card α : ℝ) := by
    have he : (∑ i, g i) = (Fintype.card α : ℝ)*g a := by
      rw [Finset.sum_congr rfl (fun i _ => hgconst i a)]
      simp [nsmul_eq_mul]
    rw [hgS] at he
    have hz : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
    exact (eq_div_iff hz.ne').2 (by linarith only [he])
  calc
    E f ≤ E x := (isMaxOn_iff.mp hmax) f hfS
    _ = E g := hg.2.symm
    _ = _ := by
      rw [show g = (fun _ => 1/(Fintype.card α : ℝ)) from funext hgp]
      simp [E,elementary_const_eval,div_pow,div_eq_mul_inv]

run_cmd do
  for result in #[``elementary_simplex_maximum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
