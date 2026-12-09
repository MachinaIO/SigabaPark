import Definitions.Def_Foundations_RandomNoncePRFMachine

namespace Foundations.RandomNoncePRFGame
open SigabaNeo Cslib Probability.PMF NonceSealTape RandomNonceChallengeTape RandomNoncePRFTape RandomNonceChallenge

theorem step (E : Cipher.Params) (J : Impl Cipher.sig) (v R : ℕ) (b : Bool) (f : W → PMF W)
    (hf : ∀ z, z.length=v → ∀ k∈(f z).support,k.length≤R) (q : Fin 1 × W) (s : Unit × Unit) :
    ((joint E J v R b (PRF.evalOracle v f) q s).map (fun z => (z.1,z.2.2))) =
      CPACipher.cpaOracle E (answer E J v f) b q s.2 := by
  obtain ⟨⟨⟩,⟨⟩⟩ := s
  cases ho : CPACipher.lorPair E b q.2 with
  | none =>
    simp [joint,ho,out,fields,EtMM.flagW,RandomNonceResponseTape.publish,CPACipher.cpaOracle,
      PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
    simp [← PMF.bind_pure_comp,Function.comp_def,PMF.bind_const]
    change ((uniformWord v).bind fun z => (PRF.evalOracle v f (0,z) ()).bind fun _ => PMF.pure (([] : W),())) = _
    simp
  | some m =>
    simp only [joint,ho,out,fields,Option.getD_some,Option.isSome_some,CPACipher.cpaOracle,answer,
      PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
    apply bind_congr_on_support
    intro z hz
    have hlen := BitString.length_of_mem_support_uniformList hz
    simp only [PRF.evalOracle,hlen,ite_true,if_pos rfl,PMF.bind_map,Function.comp_def]
    apply bind_congr_on_support
    intro k hk
    simp [List.take_of_length_le (hf z hlen k hk),EtMM.flagW,RandomNonceResponseTape.publish,
      Function.comp_def]

theorem experiment_eq (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (b : Bool)
    (A : Machine 1) (mask : PMF (W → PMF W))
    (hf : ∀ f∈mask.support,∀ z,z.length=F.inLen → ∀ k∈(f z).support,k.length≤F.outLen) :
    PRF.prfExp F mask (RandomNoncePRFMachine.machine s F E J b A) =
      experiment s F E J b A mask := by
  unfold PRF.prfExp experiment
  apply bind_congr_on_support
  intro f hf'
  rw [RandomNoncePRFMachine.machine,Machine.runWith_fixInput,RandomNoncePRFMachine.run,lift_run]
  exact ProbOracleComp.runWith_map_state _ _ Prod.snd (step E J _ _ b f (hf f hf')) _ ((),())

theorem actual (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hw : PRF.WellFormed F I) (b : Bool) (A : Machine 1) :
    let B := RandomNoncePRFMachine.machine s F E J b A
    PRF.prfExp F (PRF.realFun F I) B=experiment s F E J b A (PRF.realFun F I) ∧
      PRF.prfExp F (PRF.idealFun F) B=experiment s F E J b A (PRF.idealFun F) := by
  constructor
  · apply experiment_eq
    intro f hf z hz k hk
    obtain ⟨key,hkey,rfl⟩ := (PMF.mem_support_map_iff ..).mp hf
    exact (hw key z (BitString.length_of_mem_support_uniformList hkey) hz k hk).le
  · apply experiment_eq
    intro f hf z _ k hk
    obtain ⟨g,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hf
    have eq := (PMF.mem_support_pure_iff ..).mp hk
    rw [eq]
    exact (PRF.funWord_length _).le

end Foundations.RandomNoncePRFGame
