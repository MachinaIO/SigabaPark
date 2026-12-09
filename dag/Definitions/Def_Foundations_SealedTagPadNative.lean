import Definitions.Def_Foundations_SealedTagPadDriver
import Definitions.Def_Foundations_SealedTagWideCanonical
import Definitions.Def_Foundations_SealedTagPosterior

/-! The native real/ideal PRF encryption caller runs the typed MAC-then-counter-mode oracle. -/
namespace Foundations.SealedTagPadNative
open SigabaNeo Cslib Probability.PMF SealedTagOneSignature SealedTagTrials
open SealedTagPadDriver (config)
open SealedTagCounterRows (wide)
def proj (r : Full) := record false r.msg r.tag r.iv r.pad
def state (s : List Full) := (s.map proj,())
noncomputable def machine (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v d L m : ℕ) (hl : L≤2^d) (A : Machine 1) (x : W) :=
  SealedTagWideSecurity.observer v d L m hl (SealedTagPadDriver.machine p I k v (L*m) A) x
theorem coupling (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v d L m : ℕ) (hl : L≤2^d) (f : PRF.Funs (v+d) m)
    (T : ℕ) (q : Fin 1 × W) (s : List Full) :
    let a := config p I k v (L*m) T
    let g := SealedTagWidePort.expanded v d L m hl (SealedTagWideSecurity.guarded f)
    SealedTagPadDriver.joint a (ParallelRuntimeVector.host g) q (state s)=
      (SealedTagPosterior.fixed p I k (wide v d L m hl f) q s).map (fun z => (z.1,state z.2)) := by
  intro a g
  simp only [SealedTagPadDriver.joint,ParallelRuntimeVector.host,PMF.pure_bind,config,a,uniformWord,
    BitString.uniformList,SealedTagPosterior.fixed,PMF.bind_map,PMF.map_bind,Function.comp_def]
  apply congrArg (PMF.bind _)
  funext iv
  have h := SealedTagWideCanonical.pad v d L m hl iv f
  change g (List.ofFn iv)=_ at h
  rw [h,List.take_of_length_le (PRF.funWord_length _).le]
  by_cases hm : MAC.IsMsg p q.2 <;>
    simp only [SealedTagPadResponse.outcome,SealedTagTableTrials.read,hm,ite_true,ite_false,PMF.map_comp,
      PMF.pure_map,Function.comp_def,state,List.map_cons] <;> rfl
theorem typed (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v d L m : ℕ) (hl : L≤2^d) (f : PRF.Funs (v+d) m)
    (A : Machine 1) (x y : W) :
    (machine p I k v d L m hl A x).runWith (ParallelRuntimeVector.host (SealedTagWideSecurity.guarded f)) y ()=
      (A.runWith (SealedTagPosterior.fixed p I k (wide v d L m hl f)) x []).map (fun z => (z.1,())) := by
  rw [machine,SealedTagWideSecurity.observer,Machine.runWith_fixInput,SealedTagWidePort.online,SealedTagPadDriver.online]
  let F := SealedTagPosterior.fixed p I k (wide v d L m hl f)
  let J := SealedTagPadDriver.joint (config p I k v (L*m) A.time)
    (ParallelRuntimeVector.host (SealedTagWidePort.expanded v d L m hl (SealedTagWideSecurity.guarded f)))
  have h := Relay.runWith_stateMap F J state (coupling p I k v d L m hl f A.time) (A.machine.runOracle A.time x) []
  change A.runWith J x ([],())=(A.runWith F x []).map _ at h
  rw [h,PMF.map_comp]
  rfl
theorem security (s b v d L m : ℕ) (J : Impl PRF.sig) (hf : PRF.WellFormed (SealedTagSwitch.params s b (v+d) m) J)
    (secure : PRF.Secure (SealedTagSwitch.params s b (v+d) m) J) (p : MAC.Params) (I : Impl MAC.sig) (k : W)
    (hl : L≤2^d) (A : Machine 1) (x : W) :
    let D := SealedTagPadDriver.machine p I k v (L*m) A
    let view := fun f : PRF.Funs (v+d) m => (A.runWith (SealedTagPosterior.fixed p I k (wide v d L m hl f)) x []).map
      (fun z => (z.1,()))
    IndistBits s (fixFactor x.length*(SealedTagWidePort.overhead v d L m hl D*
      (SealedTagPadDriver.charge (config p I k v (L*m) A.time)*A.cost)))
      (outputsOne ((SealedTagSwitch.keyed s b (v+d) m J).bind view))
      (outputsOne ((uniformOfFintype _).bind view)) := by
  intro D view
  have h := SealedTagWideSecurity.security s b v d L m J hf secure hl D x
  have e : SealedTagWideSecurity.play v d L m hl D x=view := by
    funext f
    exact ((Machine.runWith_fixInput ..).trans (SealedTagWidePort.online v d L m hl D (SealedTagWideSecurity.guarded f) x)).symm.trans
      (typed p I k v d L m hl f A x [])
  rw [e] at h
  apply h.trans
  exact_mod_cast Nat.mul_le_mul_left (fixFactor x.length)
    (Nat.mul_le_mul_left (SealedTagWidePort.overhead v d L m hl D) (SealedTagPadDriver.cost p I k v (L*m) A))
end Foundations.SealedTagPadNative
