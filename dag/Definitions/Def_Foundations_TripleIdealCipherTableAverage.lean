import Definitions.Def_Foundations_TripleIdealCipherAdaptiveAtoms

/-! Averaging over an auxiliary label table preserves an ideal permutation
family. For correlated labels the result programs the third public key so
that the product of the three public permutations is the frozen standard. -/
namespace Foundations.TripleIdealCipher.TableAverage
open PermutationDomains Frozen Alignment PartialMatch AdaptiveAtoms Layers Cslib.Probability.PMF
variable {A B K X : Type}

noncomputable def mean [Fintype A] (f : A → ℝ) := (∑ a, f a)/(Fintype.card A:ℝ)
theorem equiv [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  unfold mean
  rw [e.sum_comp,Fintype.card_congr e]
theorem prod [Fintype A] [Fintype B] (f : A × B → ℝ) :
    mean f = mean (fun a => mean (fun b => f (a,b))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  ring
theorem const [Fintype A] [Nonempty A] (r : ℝ) : mean (fun _ : A => r)=r := by
  simp [mean,div_eq_iff (by positivity : (Fintype.card A:ℝ)≠0),mul_comm]

noncomputable def bit (p : Prop) : ℝ := by classical exact if p then 1 else 0
theorem mass [Fintype A] [Nonempty A] (s : Set A) :
    ((uniformOfFintype A).toOuterMeasure s).toReal=mean (fun a => bit (a∈s)) := by
  classical
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp [mean,bit,Finset.sum_boole]

variable [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
noncomputable def put (ks : Fin 3 ↪ K) (p : Tables K X) (v : Labels (Fin 3) X) : Tables K X := fun j =>
    if ks (Function.invFun ks j)=j then v (Function.invFun ks j) else p j

theorem at_key (ks : Fin 3 ↪ K) (p : Tables K X) (v : Labels (Fin 3) X) (i : Fin 3) :
    put ks p v (ks i)=v i := by simp [put,Function.leftInverse_invFun ks.injective i]

noncomputable def swap (ks : Fin 3 ↪ K) : Equiv.Perm (Tables K X × Labels (Fin 3) X) :=
  let go (z : Tables K X × Labels (Fin 3) X) := (put ks z.1 z.2,fun i => z.1 (ks i))
  let inv (z) : go (go z)=z := by
    apply Prod.ext
    · funext j
      dsimp only [go]
      by_cases h : ks (Function.invFun ks j)=j <;> simp [put,h]
    · funext i; exact at_key .. 
  ⟨go,go,inv,inv⟩

def triple : Labels (Fin 3) X ≃ Three X :=
  ⟨fun v => (v 0,v 1,v 2),fun v => ![v.1,v.2.1,v.2.2],
   fun v => by funext i;fin_cases i <;> rfl,fun _ => rfl⟩

def twist (S : Equiv.Perm X) : Equiv.Perm (Labels (Fin 3) X) :=
  Equiv.piCongrRight (fun i => Equiv.equivCongr (Equiv.refl X) (finish S i))

theorem as_put (ks : Fin 3 ↪ K) (S : Equiv.Perm X) (other : Tables K X) (v : Labels (Fin 3) X) :
    tables ks S other v = withStandard S (put ks other (twist S v)) := by
  funext u
  cases u with
  | none => rfl
  | some j => by_cases h : ks (Function.invFun ks j)=j <;> simp [tables,withStandard,put,h,twist,Equiv.equivCongr]

variable [Fintype K]
theorem independent (ks : Fin 3 ↪ K) (S : Equiv.Perm X) (f : Tables (Option K) X → ℝ) :
    mean (fun other => mean (fun v => f (tables ks S other v))) =
      mean (fun p => f (withStandard S p)) := by
  simp_rw [as_put]
  conv_lhs => congr;ext p;rw [equiv (twist S) (fun v => f (withStandard S (put ks p v)))]
  rw [← prod (fun z : Tables K X × Labels (Fin 3) X => f (withStandard S (put ks z.1 z.2)))]
  apply Eq.trans (equiv (swap ks) (fun z => f (withStandard S z.1)))
  rw [prod]
  simp_rw [const]

theorem constrained (ks : Fin 3 ↪ K) (S : Equiv.Perm X) (f : Tables (Option K) X → ℝ) :
    mean (fun other => mean (fun v : Labels (Fin 3) X => f (tables ks S other (fun i => edge v i (rotate i))))) =
      mean (fun p => f (conditioned (ks 0) (ks 1) (ks 2) (withStandard S p))) := by
  let Ψ (other : Tables K X) (z : Three X) := f (withStandard S (put ks other (triple.symm z)))
  have layer (other : Tables K X) (v : Labels (Fin 3) X) :
      f (tables ks S other (fun i => edge v i (rotate i))) = Ψ other (fromLayers S (triple v)) := by
    rw [as_put]
    congr 2
    apply congrArg (put ks other)
    funext i
    fin_cases i <;> rfl
  have hr (other : Tables K X) (v : Labels (Fin 3) X) :
      Ψ other (enforce S (triple v)) =
        f (conditioned (ks 0) (ks 1) (ks 2) (withStandard S (put ks other v))) := by
    apply congrArg f
    funext u
    cases u with
    | none => rfl
    | some j =>
      change put ks other (triple.symm (enforce S (triple v))) j = solve _ _ _ _ (some j)
      by_cases h : ks (Function.invFun ks j)=j
      · let i := Function.invFun ks j
        have hi : ks i=j := h
        rw [← hi,at_key]
        have all (l : Fin 3) : triple.symm (enforce S (triple v)) l = solve (ks 0) (ks 1) (ks 2) (withStandard S (put ks other v)) (some (ks l)) := by
          fin_cases l <;> simp [solve,firstTwo,withStandard,at_key,ks.injective.eq_iff,triple,enforce] <;> rfl
        exact all i
      · have hj : j ≠ ks 2 := by rintro rfl;exact h (by rw [Function.leftInverse_invFun ks.injective 2])
        simp [put,h,solve,hj,withStandard]
  simp_rw [layer]
  have ce (other : Tables K X) :
      mean (fun v : Labels (Fin 3) X => Ψ other (fromLayers S (triple v))) =
      mean (fun v : Labels (Fin 3) X => Ψ other (enforce S (triple v))) := by
    rw [equiv triple (fun z => Ψ other (fromLayers S z)),equiv triple (fun z => Ψ other (enforce S z))]
    rw [← equiv coordinates (fun z => Ψ other (enforce S z))]
    congr 1;funext z;congr 1
    obtain ⟨a,b,c⟩ := z
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext x;simp [coordinates,enforce,fromLayers]
  simp_rw [ce,hr]
  let g (p : Tables K X) := f (conditioned (ks 0) (ks 1) (ks 2) (withStandard S p))
  change mean (fun other => mean (fun v => g (put ks other v)))=mean g
  rw [← prod (fun z : Tables K X × Labels (Fin 3) X => g (put ks z.1 z.2))]
  apply Eq.trans (equiv (swap ks) (fun z => g z.1))
  rw [prod]
  simp_rw [const]

end Foundations.TripleIdealCipher.TableAverage
