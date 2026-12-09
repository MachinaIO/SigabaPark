import Definitions.Def_Foundations_SealedTagIntegrityDriver
import Definitions.Def_Foundations_SealedTagPadNative
import Definitions.Def_Foundations_SealedTagBlockReduction

/-! Relate the physical last pad query and the typed verifier, including malformed outputs and exact replays. -/
namespace Foundations.SealedTagIntegrityNative
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM Probability.PMF SealedTagOneSignature SealedTagTrials
open SealedTagPadDriver (config)
open SealedTagCounterRows (wide)
open SealedTagPadNative (state proj)
noncomputable def experiment (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v d L m t : ℕ) (hl : L≤2^d)
    (A : Machine 1) (x : W) (f : PRF.Funs (v+d) m) :=
  let F := wide v d L m hl f
  (A.runWith (SealedTagPosterior.fixed p I k F) x []).bind (fun z =>
    (SealedTagOpeningGame.check p I k v (L*m) t z (F (SealedTagOpeningGame.chooseIV v z))).map (fun b => ([b],())))
theorem verdict (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v d L m t : ℕ) (hl : L≤2^d)
    (f : PRF.Funs (v+d) m) (q : W) (s : List Full) :
    let F := wide v d L m hl f
    let g := SealedTagWidePort.expanded v d L m hl (SealedTagWideSecurity.guarded f)
    SealedTagFinalDecision.verdict p I k v (L*m) t q ((g (GaloisRoundPacket.field q)).take (L*m)) ((s.map proj).map wire)=
      SealedTagOpeningGame.check p I k v (L*m) t (q,s) (F (SealedTagOpeningGame.chooseIV v (q,s))) := by
  intro F g
  rw [List.map_map,show wire ∘ proj=packet from rfl]
  unfold SealedTagFinalDecision.verdict SealedTagOpeningGame.check
  by_cases h : SealedTagFinalGrammar.valid v (L*m) t q=true
  · obtain ⟨iv,u,dec,hv,ht,hn⟩ := (SealedTagFinalGrammar.grammar ..).mp h
    have eq := (EtM.decodeArgs_some dec).2
    have fields : GaloisRoundPacket.field q=iv ∧ GaloisRoundPacket.ad q=u := by
      rw [←eq];simp [GaloisRoundPacket.field,GaloisRoundPacket.ad,GaloisRoundPacket.rest,encodeTuple_cons,encodeTuple_nil]
    have e := SealedTagWideCanonical.pad v d L m hl (PRF.wordFun v iv) f
    have vi : PRF.funWord (PRF.wordFun v iv)=iv := hv ▸ PRF.funWord_wordFun iv
    change g _=PRF.funWord (F _) at e
    rw [vi] at e
    by_cases seen : q∈s.map packet <;> simp [seen,h,dec,fields.1,fields.2,hv,ht,hn,Nat.not_lt_of_ge ht,Nat.not_lt_of_ge hn,SealedTagOpeningGame.chooseIV,e,
      List.take_of_length_le (PRF.funWord_length _).le]
  · simp only [Bool.eq_false_iff.mpr h,Bool.false_and,Bool.false_eq_true,ite_false]
    cases dec : decodeArgs 2 q with
    | none => rfl
    | some zs =>
      rcases zs with _|⟨iv,_|⟨u,_|⟨z,zs⟩⟩⟩ <;> try rfl
      have bad : q∈s.map packet ∨ iv.length≠v ∨ u.length<t ∨ L*m<u.length := by
        by_contra! good
        exact h ((SealedTagFinalGrammar.grammar ..).mpr ⟨iv,u,dec,good.2.1,good.2.2.1,good.2.2.2⟩)
      simp only [bad,ite_true]
theorem observed (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v d L m t : ℕ) (hl : L≤2^d)
    (A : Machine 1) (x : W) (f : PRF.Funs (v+d) m) :
    let D := SealedTagIntegrityDriver.machine p I k v (L*m) t A
    SealedTagWideSecurity.play v d L m hl D x f=experiment p I k v d L m t hl A x f := by
  intro D
  let F := wide v d L m hl f
  let T := (SealedTagIntegrityDriver.core A).time
  let g := SealedTagWidePort.expanded v d L m hl (SealedTagWideSecurity.guarded f)
  let O := ParallelRuntimeVector.host g
  let a := config p I k v (L*m) T
  let J := SealedTagPadDriver.joint a O
  let H := SealedTagPosterior.fixed p I k F
  have h := Relay.runWith_stateMap H J state (SealedTagPadNative.coupling p I k v d L m hl f T) (A.machine.runOracle A.time x) []
  change A.runWith J x ([],())=(A.runWith H x []).map _ at h
  change D.runWith O x ()=_
  rw [SealedTagIntegrityDriver.run,h,PMF.bind_map,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext z
  simp only [SealedTagIntegrityDriver.last,ParallelRuntimeVector.host,O,PMF.pure_bind,PMF.map_comp,state,Function.comp_def]
  exact congrArg (PMF.map (fun b => ([b],()))) (verdict p I k v d L m t hl f z.1 z.2)
end Foundations.SealedTagIntegrityNative
