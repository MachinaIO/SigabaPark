import Definitions.Def_Foundations_NoncePadTerminalJob
import Definitions.Def_Foundations_MultiKeyLocalTape

/-! A single local machine for the terminal test of the nonce-MAC experiment. -/
namespace Foundations.NoncePadNativeTerminal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open NonceWordFilter (W Signed)
open NoncePadCandidate (fresh history)
open NoncePadTerminal (packet)
open NoncePadTerminalJob (request)

theorem post (d : ℕ) (raw : W) (b : Bool) (hw : raw.length≤d) :
    (MultiKeyLocalTape.post (2*d+6)).run (encodeTuple [raw,if b then encBit false else []])=
      PMF.pure (if b then raw else []) := by
  cases b
  · exact MultiKeyLocalTape.post_run _ raw false (by omega)
  · rw [MultiKeyLocalTape.post,run_parseM _ (by unfold Reserved;decide) _ (by trivial) (by rfl) _ _ _ rfl
      (by simp [encBit];omega) (by simp [PRFMAC.length_two,encBit];omega)]
    simp [MultiKeyLocalTape.mask,run_ifBlank,run_prim,Prim.apply,ld,updApp,encBit]

noncomputable def machine (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (T N B C : ℕ) :=
  let M := I.machine NonceMAC.Alg.verify
  Carry.carry (NoncePadTerminalJob.machine p T N B C) M (MultiKeyLocalTape.post (2*M.time+6)) (16*C+20)

theorem law (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (T N B C : ℕ) (k q : W) (s : Signed)
    (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z∈s,(packet z).length<B)
    (kc : k.length≤C) (qc : q.length≤C) (pc : (NonceMAC.paramsWord p).length≤C) (hc : (history s).length≤C) :
    ((machine p I T N B C).run (encodeTuple [k,q,history s])).map (MAC.Accepts ∘ StreamCipher.dec1)=
      NonceMAC.forgeryWins p I k s q := by
  let b := fresh p q s
  let u := if b then request p k q else []
  let M := I.machine NonceMAC.Alg.verify
  have hj := NoncePadTerminalJob.law p T N B C k q s hq hs hb kc qc pc hc
  have ho : NoncePadTerminalJob.out p k q s=encodeTuple [u,if b then encBit false else []] := by
    change (if b then _ else _) = _; cases e : b <;> simp [u,e]
  have len : (encodeTuple [u,if b then encBit false else []]).length≤16*C+20 := by
    cases e : b <;> simp [u,e,request,PRFMAC.length_two,encBit] <;> omega
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ u [if b then encBit false else []] (hj.trans (congrArg PMF.pure ho)) len]
  have replace : ((M.run u).bind fun w => (MultiKeyLocalTape.post (2*M.time+6)).run
      (encodeTuple [w,if b then encBit false else []])) = (M.run u).map (fun w => if b then w else []) := by
    rw [PMF.map]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    exact post _ _ _ (ElGamalM.length_le_time_of_mem M _ w hw)
  rw [replace,PMF.map_comp]
  change _=NonceMAC.forgeryWins p I k s q
  have empty : MAC.Accepts (StreamCipher.dec1 [])=false := by simp [StreamCipher.dec1,StreamCipher.decodeTuple_one_nil,MAC.Accepts]
  unfold NonceMAC.forgeryWins
  cases eq : decodeArgs 3 q with
  | none => simp [b,u,NoncePadCandidate.fresh,eq,Function.comp_def,empty];exact PMF.map_const _ false
  | some xs =>
    rcases xs with _|⟨m,_|⟨t,_|⟨v,_|⟨z,zs⟩⟩⟩⟩ <;> try (simp [b,u,NoncePadCandidate.fresh,eq,Function.comp_def,empty];exact PMF.map_const _ false)
    by_cases yes : NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ (m,t,v) ∉ s
    ·
      have hr : request p k q=encodeTuple [NonceMAC.paramsWord p,k,m,t,v] := by
        rw [←(EtM.decodeArgs_some eq).2];simp [request,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
      simp [u,b,NoncePadCandidate.fresh,eq,yes,hr,NonceMAC.accepts,NonceMAC.verify,
        Glue.out1_eq_map I NonceMAC.Alg.verify rfl,PMF.map_comp,Function.comp_def,M]
    · simp [b,u,NoncePadCandidate.fresh,eq,yes,Function.comp_def,empty];exact PMF.map_const _ false
end Foundations.NoncePadNativeTerminal
