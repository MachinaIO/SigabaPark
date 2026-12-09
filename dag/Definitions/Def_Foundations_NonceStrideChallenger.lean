import Definitions.Def_Foundations_NonceStrideChallengerPhases
import Definitions.Def_Foundations_NonceStrideXor
import Definitions.Def_Foundations_NonceChallengeUniform

namespace Foundations.NonceStrideChallenger
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine ElGamalM EtMM EtMR CTRR
open NonceSealTape (W)
open NonceStrideChallengerPhases (clock phases pad)
open NonceCounterSchedule.Game (reply hybrid)
open NonceCounterWire (params)

noncomputable def handlers (n v L m : ℕ) : Fin 1 → Relay.FwdRoutine (42+mTapes Mc0+3) 1 :=
  fun _ => fwdF (NonceStrideChallengerPhases.machine n v L m) (clock n v L m)

noncomputable def wrapper (n v L m : ℕ) (D : Machine 1) :=
  InlineFwd.fwdMachine (handlers n v L m) D [true] (clock n v L m) (L*m)

noncomputable def factor (n v L m : ℕ) :=
  InlineFwd.fwdFactor0 (handlers n v L m) (clock n v L m) (L*m) 1 * InlineFwd.wsFactor 1

theorem wrap_cost (n v L m : ℕ) (D : Machine 1) : (wrapper n v L m D).cost≤factor n v L m*D.cost :=
  InlineFwd.cost_fwdMachine_le .. 

noncomputable def outer (n v L : ℕ) (g : W → PMF W) (q : Fin 1 × W) (u : Unit) :=
  (pad n v L g q.2).map fun w => (w,u)

theorem wrap_law (n v L m : ℕ) (hm : 0 < m) (hc : 2^v*L≤2^n)
    (g : W → PMF W) (hg : PRFMAC.DetFun n m g) (D : Machine 1) (x : W) :
    (wrapper n v L m D).runWith (PRF.evalOracle n g) x () = D.runWith (outer n v L g) x () := by
  let joined := fun (q : Fin 1 × W) (s : Unit × Unit) => ((outer n v L g) q s.2).map (fun z => (z.1,(),z.2))
  let O := PRF.evalOracle n g
  have route (o : Fin 1) (q : W) (s : Unit) :
      Relay.FwdRuns O (handlers n v L m o) (Inline.layout q [] [true])
        (fun t => (joined (o,q) (s,t)).map fun z => (Inline.layout q z.1 [true],z.2.2)) := by
    simp only [layout_G (Mc := Mc0)]
    have h := fwdRuns_of_sruns O _ _ (phases n v L m hc) (G Mc0 q (lv [] [true])) ⟨q,rfl⟩
    simpa only [handlers,joined,outer,PMF.map_comp,Function.comp_def,O,NonceStrideChallengerPhases.law n v L m hc hm g hg] using h
  rw [wrapper,InlineFwd.runWith_fwdMachine (handlers n v L m) D [true] (clock n v L m) (L*m) O
    (fun _ : Unit => [true]) (fun _ => True) joined (fun _ => le_rfl)
    (fun o q s _ _ => route o q s) (by
      intro o q s t _ _ z hz
      obtain ⟨w,hw,h⟩ := CTR.padW_det g hg (NonceStrideMultiply.base n L (q.take v)) L 0
      simp only [joined,outer,pad,h,PMF.pure_map,PMF.mem_support_pure_iff] at hz
      subst z;exact ⟨trivial,hw.le⟩) () trivial rfl]
  exact ProbOracleComp.runWith_map_state joined (outer n v L g) Prod.snd
    (fun q s => by simp only [joined,PMF.map_comp,Function.comp_def];exact PMF.map_id _) _ ((),())

def width (p : Cipher.Params) (L m : ℕ) := (Cipher.paramsWord p).length+L*m+p.msgLens.sup id+1

noncomputable def machine (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (b : Bool) (A : Machine 1) :=
  let J := NonceStrideXor.impl (width p L F.outLen)
  wrapper F.inLen v L F.outLen (NonceChallengeHost.machine (params p v) p J (L*F.outLen) true b A)

noncomputable def budget (p : Cipher.Params) (F : PRF.Params) (v L T a : ℕ) :=
  factor F.inLen v L F.outLen * NonceChallengeHost.budget (params p v) p T (L*F.outLen)
    (NonceStrideXor.machine (width p L F.outLen)).cost a

theorem cost (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (b : Bool) (A : Machine 1) :
    (machine p F v L b A).cost≤budget p F v L A.time A.cost :=
  (wrap_cost ..).trans (Nat.mul_le_mul_left _ (NonceChallengeHost.cost (params p v) p _ _ true b A))

theorem game (p : Cipher.Params) (F : PRF.Params) (v L : ℕ) (hn : 2^v*L≤2^F.inLen) (hm : 0 < F.outLen)
    (b : Bool) (A : Machine 1) (law : PMF (W → PMF W)) (hw : ∀ g∈law.support,PRFMAC.DetFun F.inLen F.outLen g) :
    PRF.prfExp F law (machine p F v L b A) = (hybrid (params p v) F L hn law b A).map (fun z => (z.1,())) := by
  unfold PRF.prfExp NonceCounterSchedule.Game.hybrid
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro g hg
  rw [machine,wrap_law _ _ _ _ hm hn g (hw g hg)]
  apply NonceChallengeHost.observed
  apply NonceChallengeExperiment.step
  intro l r iv hl eq hv us
  have hr : Cipher.IsMsg p r := by change r.length∈p.msgLens;rw [←eq];exact hl
  have hmsg : Cipher.IsMsg p (if b then r else l) := by cases b <;> assumption
  have hi : iv.length=v := hv
  have hlen : (if b then r else l).length≤p.msgLens.sup id := Finset.le_sup (f:=id) hmsg
  have hs := CTR.padW_det g (hw _ hg) (NonceStrideMultiply.base F.inLen L iv) L 0
  obtain ⟨mask,hmask,heq⟩ := hs
  simp only [NonceChallengeExchange.answer,ite_true,outer,pad,List.take_of_length_le hi.le,
    reply,
    heq,PMF.pure_map,PMF.pure_bind,List.take_of_length_le hmask.le]
  rw [NonceStrideXor.law _ _ _ _ (by unfold width;omega) (by unfold width;omega) (by unfold width;omega)]
  simp only [NonceChallengeReply.publish,List.cons_ne_nil,if_false,PMF.pure_map]
  rw [NonceStrideGame.input_list F (params p v).nonceLen L hn iv hv,NonceStrideGame.collect_pad,heq,PMF.pure_map,PMF.pure_map]

end Foundations.NonceStrideChallenger
