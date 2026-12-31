module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Obstruction
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Normalize

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] {a b d i : ℕ}

def point (d : ℕ) (f : F[X]) : Option F → F
  | none => f.coeff d
  | some x => f.eval x

theorem point_mul {f g : F[X]} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) (x : Option F) :
    point (a+b) (f*g) x = point a f x * point b g x := by
  cases x
  · exact coeff_mul_add_eq_of_natDegree_le hf hg
  · exact eval_mul

theorem point_pow {f : F[X]} (hf : f.natDegree ≤ a) (i : ℕ) (x : Option F) :
    point (i*a) (f^i) x = (point a f x)^i := by
  induction i with
  | zero => cases x <;> simp [point]
  | succ i ih =>
    rw [Nat.succ_mul,pow_succ,point_mul (by rw [natDegree_pow];exact Nat.mul_le_mul_left _ hf) hf,
      ih,pow_succ]

theorem point_X (hi : i ≤ a) (x : Option F) :
    point a (X^i) x = point 1 1 x ^ (a-i) * point 1 X x ^ i := by
  cases x with
  | none =>
    by_cases h : a = i
    · simp [point,h]
    simp [point,coeff_X_pow,coeff_one,h,zero_pow (by omega : a-i ≠ 0)]
  | some x => simp [point]

def encode (α : I → Option F) (v : I → F) (a : ℕ) : F[X] →ₗ[F] (I → F) where
  toFun f i := v i * point a f (α i)
  map_add' := by
    intro f g
    ext i
    cases e : α i <;> simp [point,e,mul_add]
  map_smul' := by
    intro c f
    ext i
    cases e : α i <;> simp [point,e,mul_left_comm]

def grs (α : I → Option F) (v : I → F) (a : ℕ) : Code F I :=
  (degreeLT F (a+1)).map (encode α v a)

theorem lt_iff {f : F[X]} : f ∈ degreeLT F (a+1) ↔ f.natDegree ≤ a := by
  rw [mem_degreeLT]
  constructor
  · intro h
    by_cases h0 : f = 0
    · simp [h0]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h0).mpr h)
  · exact fun h => degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h)

theorem mem_grs {α : I → Option F} {v x : I → F} :
    x ∈ grs α v a ↔ ∃ f : F[X], f.natDegree ≤ a ∧ ∀ i, v i*point a f (α i) = x i := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,lt_iff.mp hf,fun _ => rfl⟩
  · rintro ⟨f,hf,he⟩
    exact ⟨f,lt_iff.mpr hf,funext he⟩

theorem point_unique {α : I → Option F} (ha : Function.Injective α)
    {T : Finset I} (ht : a < T.card) {f : F[X]} (hf : f.natDegree ≤ a)
    (hz : ∀ i ∈ T, point a f (α i) = 0) : f = 0 := by
  classical
  let U := T.image α
  let V := (U.erase none).image (fun z => z.getD 0)
  have hv : V.card = (U.erase none).card := by
    apply card_image_of_injOn
    intro p hp r hr he
    have := (mem_erase.mp hp).1
    have := (mem_erase.mp hr).1
    cases p <;> cases r <;> simp_all
  have hu : U.card = T.card := card_image_of_injective _ ha
  by_contra hn
  have hv' : f.natDegree < V.card := by
    by_cases h : none ∈ U
    · rw [hv,card_erase_of_mem h,hu]
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      have hh := hz i hi
      rw [he,point] at hh
      have hne : f.natDegree ≠ a := by
        intro hd
        rw [← hd,coeff_natDegree] at hh
        exact leadingCoeff_ne_zero.mpr hn hh
      omega
    rw [hv,erase_eq_of_notMem h,hu]
    omega
  apply hn
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ V _ (by simpa using hv')
  intro x hx
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
  obtain ⟨hne,hm⟩ := mem_erase.mp hz'
  obtain ⟨i,hi,he⟩ := mem_image.mp hm
  have hh := hz i hi
  rw [he] at hh
  cases z
  · contradiction
  · exact hh.trans (eval_zero.symm)

variable [Fintype I] {α : I → Option F} {v : I → F}

theorem grs_dim (ha : Function.Injective α) (hv : ∀ i, v i ≠ 0)
    (hn : a < Fintype.card I) : finrank F (grs α v a) = a+1 := by
  let T := (encode α v a).comp (degreeLT F (a+1)).subtype
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Subtype.ext
    exact point_unique ha (T := univ) (by rwa [card_univ]) (lt_iff.mp f.prop)
      (fun i _ => (mul_eq_zero.mp (congrFun hf i)).resolve_left (hv i))
  have he : LinearMap.range T = grs α v a := by
    unfold T; rw [LinearMap.range_comp,Submodule.range_subtype]
    rfl
  rw [← he,LinearMap.finrank_range_of_inj hi,(degreeLTEquiv F (a+1)).finrank_eq,finrank_pi,Fintype.card_fin]

theorem grs_mds (ha : Function.Injective α) (hv : ∀ i, v i ≠ 0)
    (hn : a < Fintype.card I) : IsMDS (grs α v a) := by
  intro x hx hne T hz
  rw [grs_dim ha hv hn]
  by_contra! h
  obtain ⟨f,hf,he⟩ := mem_grs.mp hx
  have hh := point_unique ha (T := T) h hf (fun i hi =>
    (mul_eq_zero.mp ((he i).trans (hz i hi))).resolve_left (hv i))
  apply hne
  ext i
  rw [← he,hh]
  cases α i <;> simp [point]

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
