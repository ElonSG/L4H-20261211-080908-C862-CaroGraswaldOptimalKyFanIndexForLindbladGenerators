import Bridge
open Matrix Finset CB5D
noncomputable section
namespace C862.Rational
variable {d k : ℕ}

def axis (x y : Index d) : ℂ := if y=x then 1 else 0

def mix (p q x y : Index d) : ℂ :=
  if x=p then 4/5 * axis p y + 3/5 * axis q y
  else if x=q then 3/5 * axis p y - 4/5 * axis q y
  else -axis x y

lemma test (p q x : Index d) (z : Index d → ℂ) :
    ∑ i, star (mix p q x i) * z i =
    if x=p then 4/5 * z p + 3/5 * z q
    else if x=q then 3/5 * z p - 4/5 * z q
    else -z x := by
  by_cases h : x=p
  · norm_num [mix,h,axis,star_add,apply_ite (starRingEnd ℂ),map_ofNat,add_mul,mul_ite,ite_mul,sum_add_distrib]
  by_cases g : x=q
  · norm_num [mix,show q ≠ p by exact g ▸ h,g,axis,star_sub,apply_ite (starRingEnd ℂ),map_ofNat,sub_mul,mul_ite,ite_mul]
  simp [mix,h,g,axis,ite_mul]

lemma mix_orth {p q : Index d} (hpq : p ≠ q) (x y : Index d) :
    ∑ i, star (mix p q x i) * mix p q y i = if x=y then 1 else 0 := by
  rw [test]
  by_cases xp : x=p
  · subst x
    by_cases yp : y=p
    · subst y; norm_num [mix,axis,hpq,hpq.symm]
    by_cases yq : y=q
    · subst y; norm_num [mix,axis,hpq,hpq.symm]
    simp [mix,axis,yp,yq,Ne.symm yp,Ne.symm yq]
  by_cases xq : x=q
  · subst x
    by_cases yp : y=p
    · subst y; norm_num [mix,axis,hpq,hpq.symm]
    by_cases yq : y=q
    · subst y; norm_num [mix,axis,hpq,hpq.symm]
    simp [mix,axis,hpq.symm,yp,yq,Ne.symm yp,Ne.symm yq]
  by_cases yp : y=p
  · subst y; simp [mix,axis,xp,xq]
  by_cases yq : y=q
  · subst y; simp [mix,axis,xp,xq]
  simp [mix,axis,xp,xq,yp,yq]

def unitJump (a b : Fin d) : SmallMatrix d :=
  fun i j => if i=a ∧ j=b then 1 else 0

lemma unit_mass (a b : Fin d) : mass (unitJump a b)=1 := by
  simp [mass,unitJump,ite_and,apply_ite Complex.normSq]

lemma gram (a b i j : Fin d) : gramEntry (unitJump a b) i j =
    if i=b ∧ j=b then 1 else 0 := by
  by_cases hi : i=b <;> by_cases hj : j=b <;>
    simp [gramEntry,unitJump,hi,hj]

def contribution (b : Fin d) (x : Index d) : ℝ :=
  (if x.1=b then 1 else 0) + (if x.2=b then 1 else 0) + (if x=(b,b) then 1/5 else 0)

lemma term (a b : Fin d) (hab : a ≠ b) (x : Index d) :
    contribution b x ≤
      (∑ i, ∑ j, star (mix (a,a) (b,b) x i) * frozenB (unitJump a b) i j * axis x j).re := by
  simp only [axis,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [test (a,a) (b,b) x (fun i => frozenB (unitJump a b) i x)]
  by_cases xp : x=(a,a)
  · subst x; norm_num [contribution,frozenB,gram,unitJump,hab,hab.symm]
  by_cases xq : x=(b,b)
  · subst x; norm_num [contribution,frozenB,gram,unitJump,hab,hab.symm]
  rw [ite_eq_right xp,ite_eq_right xq]
  have h : ¬ (x.1 = a ∧ x.1 = b) := fun t => hab (t.1.symm.trans t.2)
  by_cases i : x.1=b <;> by_cases j : x.2=b <;>
    norm_num [contribution,xq,frozenB,gram,unitJump,h,i,j,hab.symm]


lemma total (b : Fin d) :
    ∑ x, contribution b x = 2*(d:ℝ)+1/5 := by
  unfold contribution
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq']
  have f : ∑ x : Index d, (if x.1=b then (1:ℝ) else 0) = d := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp
  have g : ∑ x : Index d, (if x.2=b then (1:ℝ) else 0) = d := by
    rw [Fintype.sum_prod_type]
    simp
  rw [f,g]
  simp only [mem_univ,ite_true]
  ring

lemma choose_set (b : Fin d) (lo : 2*d-2 < k) (hi : k ≤ d*d) :
    ∃ f : Fin k → Index d, Function.Injective f ∧
      ∑ i, contribution b (f i) = 2*(d:ℝ)+1/5 := by
  let r := ({b} : Finset (Fin d)) ×ˢ (univ : Finset (Fin d))
  let c := (univ : Finset (Fin d)) ×ˢ ({b} : Finset (Fin d))
  have t : r ∩ c = {(b,b)} := by
    ext ⟨i,j⟩
    simp [r,c,eq_comm]
  have sz := card_union_add_card_inter r c
  rw [t,card_singleton,show r.card=d by simp [r],show c.card=d by simp [c]] at sz
  obtain ⟨s,sub,_,card⟩ := exists_subsuperset_card_eq (n:=k) (subset_univ (r ∪ c))
    (by omega) (by simpa [Fintype.card_prod] using hi)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s=k by simpa using card)).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  have eq := e.sum_comp (fun p : s => contribution b p.val)
  refine eq.trans ((sum_attach s (contribution b)).trans (Eq.trans ?_ (total b)))
  apply sum_subset (subset_univ s)
  rintro ⟨i,j⟩ _ no
  have u : (i,j) ∉ r ∪ c := fun h => no (sub h)
  simp [r,c] at u
  simp [contribution,Ne.symm u.1,Ne.symm u.2]

theorem violation (hd : 2 ≤ d) (lo : 2*d-2 < k) (hi : k ≤ d*d) :
    ¬ Admissible d k := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hab : a ≠ b := fun h => absurd (congrArg Fin.val h) (by decide : (0:ℕ) ≠ 1)
  have hp : (a,a) ≠ (b,b) := fun h => hab (congrArg Prod.fst h)
  obtain ⟨f,inj,eq⟩ := choose_set b lo hi
  let u := fun i => mix (a,a) (b,b) (f i)
  let v := fun i => axis (f i)
  have hu : Orthonormal u := by
    intro i j
    simp only [u,mix_orth hp,inj.eq_iff]
  have hv : Orthonormal v := by
    intro i j
    simp [v,axis,inj.eq_iff,eq_comm]
  intro h
  have ub := h.2 (unitJump a b) u v hu hv
  rw [unit_mass,mul_one] at ub
  have lb : ∑ i, contribution b (f i) ≤ score (unitJump a b) u v :=
    sum_le_sum fun i _ => term a b hab (f i)
  linarith only [lb,eq,ub]

end C862.Rational
#print axioms C862.Rational.violation
