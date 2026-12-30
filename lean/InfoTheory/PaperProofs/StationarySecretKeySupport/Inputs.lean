import InfoTheory.PaperProofs.StationarySecretKeySupport.Hardware

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Independent sources and independent private seeds for the direct code.
Only the reference terminal receives the initial draw as a seed. -/

theorem map_inj_mass {X Y : Type} [Fintype X] [Fintype Y] (p : ProbDist X)
    (f : X → Y) (inj : Function.Injective f) (x : X) : (p.map f).pmf (f x) = p.pmf x := by
  classical
  simp [ProbDist.map,inj.eq_iff]

theorem injection_law {X Y : Type} [Fintype X] [Fintype Y] (p : ProbDist X)
    (q : ProbDist Y) (f : X → Y) (inj : Function.Injective f)
    (m : ∀ x, q.pmf (f x) = p.pmf x) : p.map f = q := by
  classical
  have le (y : Y) (_ : y ∈ Finset.univ) : (p.map f).pmf y ≤ q.pmf y := by
    by_cases h : ∃ x, f x = y
    · obtain ⟨x,rfl⟩ := h
      rw [map_inj_mass p f inj,m]
    · push Not at h
      simp [ProbDist.map,h,q.nonneg]
  exact pd_ext fun y => (Finset.sum_eq_sum_iff_of_le le).mp
    ((p.map f).sum_one.trans q.sum_one.symm) y (Finset.mem_univ y)

variable {J : Source} {T : Type} (D : Scheme J T)
abbrev Initial := Vec J D.s × Fin D.e
abbrev RunSpace (r : ℕ) := Path (Vec J D.s) (Fin D.e) (Letter J × Vec J D.r) r
abbrev Seed (r : ℕ) := Tape (Option (Initial D)) (Fin D.r) r

def startCoin (i : Fin J.m) (w : Initial D) : Option (Initial D) :=
  if i = J.ref then some w else none

def seedDist (i : Fin J.m) : (r : ℕ) → ProbDist (Seed D r) :=
  Nat.rec (motive := fun r => ProbDist (Seed D r)) (D.init.map (startCoin D i))
    (fun _ q => q.prod (D.coins i))

def seedAt (i : Fin J.m) : (r : ℕ) → RunSpace D r → Seed D r :=
  Nat.rec (motive := fun r => RunSpace D r → Seed D r) (startCoin D i)
    (fun _ prev w => (prev w.1,w.2.2 i))

def samples : (r : ℕ) → RunSpace D r → Fin r → Letter J :=
  Nat.rec (motive := fun r => RunSpace D r → Fin r → Letter J) (fun _ i => Fin.elim0 i)
    (fun _ prev w => Fin.snoc (α := fun _ => Letter J) (prev w.1) w.2.1)

theorem samples_earlier {r : ℕ} (w : RunSpace D (r+1)) (j : Fin r) :
    samples D (r+1) w j.castSucc = samples D r w.1 j :=
  Fin.snoc_castSucc (α := fun _ => Letter J) w.2.1 (samples D r w.1) j

theorem samples_last {r : ℕ} (w : RunSpace D (r+1)) :
    samples D (r+1) w (Fin.last r) = w.2.1 :=
  Fin.snoc_last (α := fun _ => Letter J) _ _

theorem inputs_injective (r : ℕ) (w v : RunSpace D r)
    (a : ∀ j, samples D r w j = samples D r v j)
    (c : ∀ i, seedAt D i r w = seedAt D i r v) : w = v := by
  induction r with
  | zero =>
    have t := c J.ref
    change startCoin D J.ref w = startCoin D J.ref v at t
    simp only [startCoin,↓reduceIte] at t
    exact Option.some.inj t
  | succ r ih =>
    have e := a (Fin.last r)
    rw [samples_last,samples_last] at e
    refine Prod.ext (ih w.1 v.1 ?_ ?_) (Prod.ext e (funext fun i => ?_))
    · intro j
      simpa only [samples_earlier] using a j.castSucc
    · intro i
      exact congrArg (@Prod.fst (Seed D r) (Fin D.r)) (c i)
    · exact congrArg (@Prod.snd (Seed D r) (Fin D.r)) (c i)

theorem initial_mass (x : Initial D) :
    (∏ i, (D.init.map (startCoin D i)).pmf (startCoin D i x)) = D.init.pmf x := by
  classical
  rw [Finset.prod_eq_single J.ref]
  · exact map_inj_mass _ _ (fun u v h => by simpa [startCoin] using h) _
  · intro i _ hi
    simp [ProbDist.map,startCoin,hi,D.init.sum_one]
  · simp

theorem run_mass (r : ℕ) (w : RunSpace D r) :
    (∏ j, J.P.pmf (samples D r w j)) *
      (∏ i, (seedDist D i r).pmf (seedAt D i r w)) = (pathLaw (machine D) r).pmf w := by
  induction r with
  | zero =>
    rw [Finset.prod_of_isEmpty,one_mul]
    exact initial_mass D w
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [samples_earlier,samples_last]
    change (_ * _) * (∏ i, (seedDist D i r).pmf (seedAt D i r w.1) *
        (D.coins i).pmf (w.2.2 i)) =
      (pathLaw (machine D) r).pmf w.1 * (J.P.pmf w.2.1 * ∏ i, (D.coins i).pmf (w.2.2 i))
    rw [Finset.prod_mul_distrib,mul_mul_mul_comm]
    exact congrArg (fun t => t * (J.P.pmf w.2.1 * ∏ i, (D.coins i).pmf (w.2.2 i))) (ih w.1)

abbrev Many (k r d : ℕ) := (Fin k → RunSpace D r) × (Fin d → Letter J)
abbrev Alphabet (k r : ℕ) := Fintype.card (Fin k → Seed D r)
def manyLaw (k r d : ℕ) : ProbDist (Many D k r d) :=
  (iidDist (pathLaw (machine D) r) k).prod (iidDist J.P d)

variable {k r d : ℕ}

def concatenation (w : Many D k r d) : Fin (k*r+d) → Letter J :=
  Fin.append (fun j => samples D r (w.1 (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2)
    w.2

def seeds (w : Many D k r d) (i : Fin J.m) : Fin (Alphabet D k r) :=
  Fintype.equivFin _ (fun a => seedAt D i r (w.1 a))

def privateLaw (k r : ℕ) (i : Fin J.m) : ProbDist (Fin (Alphabet D k r)) :=
  (iidDist (seedDist D i r) k).map (Fintype.equivFin _)

theorem position (w : Many D k r d) (a : Fin k) (j : Fin r) :
    concatenation D w (Fin.castAdd d (finProdFinEquiv (a,j))) = samples D r (w.1 a) j := by
  rw [concatenation,Fin.append_left,Equiv.symm_apply_apply]

theorem seed_eq (w v : Many D k r d) (i : Fin J.m) (h : seeds D w i = seeds D v i) (a : Fin k) :
    seedAt D i r (w.1 a) = seedAt D i r (v.1 a) :=
  congrFun ((Fintype.equivFin _).injective h) a

theorem many_injective :
    Function.Injective (fun w : Many D k r d => (concatenation D w,seeds D w)) := by
  intro w v h
  obtain ⟨t,s⟩ := Prod.mk.inj h
  refine Prod.ext (funext fun a => inputs_injective D r _ _ (fun j => ?_)
    (fun i => seed_eq _ _ _ i (congrFun s i) a)) (funext fun j => ?_)
  · simpa only [position] using congrFun t (Fin.castAdd d (finProdFinEquiv (a,j)))
  · simpa only [concatenation,Fin.append_right] using congrFun t (Fin.natAdd (k*r) j)

theorem concat_mass (w : Many D k r d) :
    (iidDist J.P (k*r+d)).pmf (concatenation D w) =
      (∏ a, ∏ j, J.P.pmf (samples D r (w.1 a) j)) * (iidDist J.P d).pmf w.2 := by
  change (∏ i : Fin (k*r+d), J.P.pmf (concatenation D w i)) = _
  rw [Fin.prod_univ_add]
  congr 1
  · rw [← Fintype.prod_prod_type' (fun a j => J.P.pmf (samples D r (w.1 a) j))]
    symm
    refine Fintype.prod_equiv finProdFinEquiv _ _ ?_
    rintro ⟨a,j⟩
    rw [position]
  · simp [concatenation,iidDist]

theorem seeds_mass (w : Many D k r d) :
    (piProdDist (privateLaw D k r)).pmf (seeds D w) =
      ∏ a, ∏ i, (seedDist D i r).pmf (seedAt D i r (w.1 a)) := by
  rw [Finset.prod_comm]
  change (∏ i, (privateLaw D k r i).pmf (seeds D w i)) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  exact map_inj_mass _ _ (Fintype.equivFin _).injective _

theorem independent_inputs (k r d : ℕ) :
    (manyLaw D k r d).map (fun w => (concatenation D w,seeds D w)) =
      (iidDist J.P (k*r+d)).prod (piProdDist (privateLaw D k r)) := by
  apply injection_law _ _ _ (many_injective D)
  intro w
  change (iidDist _ _).pmf (concatenation D w) * (piProdDist _).pmf (seeds D w) =
    (∏ a, (pathLaw (machine D) r).pmf (w.1 a)) * (iidDist J.P d).pmf w.2
  rw [concat_mass,seeds_mass,mul_right_comm,← Finset.prod_mul_distrib]
  simp_rw [run_mass]

run_cmd do
  for result in #[``map_inj_mass,
      ``injection_law,
      ``samples_earlier,
      ``samples_last,
      ``inputs_injective,
      ``initial_mass,
      ``run_mass,
      ``position,
      ``seed_eq,
      ``many_injective,
      ``concat_mass,
      ``seeds_mass,
      ``independent_inputs] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
