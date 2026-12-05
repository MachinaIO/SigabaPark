import Definitions.Def_Foundations_SealedTagIntegrityNative
import Definitions.Def_Foundations_SealedTagTrialBound
import Definitions.Def_Foundations_Impl_PRPSwitch

/-! The concrete PRF and one-time MAC costs in the terminal authenticity experiment of Theorem 9.3. -/
namespace Foundations.SealedTagIntegritySecurity
open SigabaNeo Cslib Probability.PMF SealedTagOneSignature
open SealedTagCounterRows (wide)
open SealedTagTableSecurity (average)
noncomputable def cost (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v d L m t : ℕ) (hl : L≤2^d) (A : Machine 1) (x : W) :=
  let V := SealedTagIntegrityDriver.machine p I k v (L*m) t A
  fixFactor x.length*(SealedTagWidePort.overhead v d L m hl V*
    (SealedTagIntegrityDriver.charge (SealedTagPadDriver.config p I k v (L*m) (SealedTagIntegrityDriver.core A).time) t*(30*(2*(A.time+2)^2*A.cost))))
theorem bits (s b v d L m t : ℕ) (J : Impl PRF.sig) (hf : PRF.WellFormed (SealedTagSwitch.params s b (v+d) m) J)
    (secure : PRF.Secure (SealedTagSwitch.params s b (v+d) m) J) (p : MAC.Params) (I : Impl MAC.sig) (k : W)
    (hl : L≤2^d) (A : Machine 1) (x : W) :
    let game := fun D : PMF (PRF.Funs (v+d) m) => (SealedTagTableSecurity.experiment p I k v (L*m) t A x (D.map (wide v d L m hl)) true).toReal
    IndistBits s (cost p I k v d L m t hl A x) (game (SealedTagSwitch.keyed s b (v+d) m J)) (game (uniformOfFintype _)) := by
  intro game
  let V := SealedTagIntegrityDriver.machine p I k v (L*m) t A
  have h := SealedTagWideSecurity.security s b v d L m J hf secure hl V x
  have eq (D : PMF (PRF.Funs (v+d) m)) : outputsOne (D.bind (SealedTagWideSecurity.play v d L m hl V x))=game D := by
    let Y := SealedTagTableSecurity.experiment p I k v (L*m) t A x (D.map (wide v d L m hl))
    have dist : D.bind (SealedTagWideSecurity.play v d L m hl V x)=Y.map (fun b => ([b],())) := by
      simp only [Y,SealedTagTableSecurity.experiment,PMF.bind_map,PMF.map_bind,Function.comp_def]
      apply congrArg (PMF.bind D)
      funext f
      exact SealedTagIntegrityNative.observed p I k v d L m t hl A x f
    rw [dist]
    change outputsOne (Y.map _)=(Y true).toReal
    unfold outputsOne prob
    rw [PMF.toOuterMeasure_map_apply,← PMF.toOuterMeasure_apply_singleton]
    congr 2;ext b;cases b <;> simp
  dsimp only at h
  rw [eq,eq] at h
  apply h.trans
  exact_mod_cast Nat.mul_le_mul_left (fixFactor x.length) (Nat.mul_le_mul_left (SealedTagWidePort.overhead v d L m hl V)
    (SealedTagIntegrityDriver.cost p I k v (L*m) t A))
noncomputable def maxCost (p : MAC.Params) (I : Impl MAC.sig) (v d L m t : ℕ) (hl : L≤2^d) (A : Machine 1) (x : W) :=
  Finset.univ.sup (fun k : BitString p.keyLen => cost p I (PRF.funWord k) v d L m t hl A x)
theorem integrity (s b v d L m t : ℕ) (J : Impl PRF.sig) (hf : PRF.WellFormed (SealedTagSwitch.params s b (v+d) m) J)
    (secure : PRF.Secure (SealedTagSwitch.params s b (v+d) m) J) (p : MAC.Params) (I : Impl MAC.sig) (hl : L≤2^d)
    (fits : ∀ z,MAC.IsMsg p z → z.length+t≤L*m)
    (width : ∀ k∈(uniformWord p.keyLen).support,∀ z,MAC.IsMsg p z → ∀ tag∈(MAC.sign p I k z).support,tag.length=t)
    (quota : ∀ M : Machine 1,WinBits p.secBits M.cost (prob (EtM.OneTime.forge p I M) (·=true))) (A : Machine 1) (x : W) :
    (average p I v (L*m) t A x ((SealedTagSwitch.keyed s b (v+d) m J).map (wide v d L m hl)) true).toReal≤
      Real.sqrt ((maxCost p I v d L m t hl A x:ℝ)/2^s)+(A.time.choose 2:ℝ)/2^v+
        (∑ j∈Finset.range A.time,(SealedTagTrialBound.budget p I v (L*m) t j A x:ℝ)/2^p.secBits)+
        (SealedTagFreshMachine.budget p (L*m) t:ℝ)/2^p.secBits := by
  let D := SealedTagSwitch.keyed s b (v+d) m J
  let U := uniformOfFintype (PRF.Funs (v+d) m)
  let F := wide v d L m hl
  let C := maxCost p I v d L m t hl A x
  let gam := fun (dist : PMF (PRF.Funs (v+d) m)) (k : BitString p.keyLen) =>
    SealedTagTableSecurity.experiment p I (PRF.funWord k) v (L*m) t A x (dist.map F)
  have gap := PRPSwitch.abs_bind_sub_le (uniformOfFintype (BitString p.keyLen)) (gam D) (gam U) true
    (Real.sqrt ((C:ℝ)/2^s)) (Real.sqrt_nonneg _) (by
      intro k
      have hk := bits s b v d L m t J hf secure p I (PRF.funWord k) hl A x
      have hc : cost p I (PRF.funWord k) v d L m t hl A x≤C := Finset.le_sup (f:=fun z : BitString p.keyLen => cost p I (PRF.funWord z) v d L m t hl A x) (Finset.mem_univ k)
      let diff := (gam D k true).toReal-(gam U k true).toReal
      change (2:ℝ)^s*diff^2≤_ at hk
      have hsq : diff^2≤(C:ℝ)/2^s := (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact hk.trans (by exact_mod_cast hc))
      exact (Real.sqrt_sq_eq_abs diff) ▸ Real.sqrt_le_sqrt hsq)
  have avg (dist : PMF (PRF.Funs (v+d) m)) :
      (uniformOfFintype (BitString p.keyLen)).bind (gam dist)=average p I v (L*m) t A x (dist.map F) := by
    simp [average,uniformWord,BitString.uniformList,gam,PMF.bind_map,Function.comp_def,PRF.funWord]
  rw [avg,avg,show U.map F=uniformOfFintype _ from SealedTagCounterRows.random ..] at gap
  have ideal := SealedTagTableSecurity.average_bound p I v (L*m) t fits width quota A x
  have costs := Finset.sum_le_sum (s:=Finset.range A.time) (fun j _ => SealedTagTrialBound.bound p I v (L*m) t j A x quota)
  have one := le_abs_self ((average p I v (L*m) t A x (D.map F) true).toReal-
    (average p I v (L*m) t A x (uniformOfFintype _) true).toReal)
  change _≤Real.sqrt ((C:ℝ)/2^s)+_+_+_
  linarith
end Foundations.SealedTagIntegritySecurity
