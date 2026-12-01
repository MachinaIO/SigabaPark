import Definitions.Def_Foundations_SigmaReplayFixedWidth
import Definitions.Def_Foundations_OkamotoSingleSampled
import Definitions.Def_Foundations_SigmaActiveFiveFork

/-! Retain the sampled witness and external group element across a native fork.
Only the fork kernel handles the private-key packet. Its caller receives one
scalar from the collision solver. All layouts are fixed before key sampling. -/
namespace Foundations.OkamotoClockedInverter
open SigabaNeo SigabaNeo.Tape.Prog Cslib DLog SchnorrM SchnorrM.SchnorrImpl SigmaShares
open RSAHashStages RSAHashWires ShamirRoot GQTape OkamotoCollisionTape
def pairLen (P : ZpParams) := limbs2 (Sw P) (Sw P)
def keyLen (P : ZpParams) := limbs2 P.width (pairLen P)
def input (P : ZpParams) (H key : List Bool) := encodeTuple [key,H]
noncomputable def setup (P : ZpParams) (t : ℕ) :=
  seq (routeN P.width [] (tuple [.input,.input]))
    (first (limbs2 P.width P.width) (SigmaParallel.stage (OkamotoClosedKey.keygen P t)))
noncomputable def fork (P : ZpParams) (F : Machine) :=
  save [keyLen P,P.width] .input (SigmaParallel.stage (SigmaReplayFixedWidth.backend (pairLen P) F))
def factors (P : ZpParams) : Expr :=
  let s := Sw P
  let secret := secondField 1 P.width (pairLen P)
  tuple [.payload s secret,.payload s (.drop (2*s+1) secret),firstField 0 s,secondField 0 s s]
noncomputable def stage (P : ZpParams) (v : P.Valid) (t : ℕ) (F : Machine) :=
  seq (setup P t) (seq (fork P F) (seq (route [pairLen P,keyLen P,P.width] (factors P)) (solve P v)))
theorem keySize (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h a b : ZMod P.q) :
    (OkamotoSampledFork.packet P v h (a,b)).length=keyLen P := by
  change (encodeTuple [Schnorr.grp P _,encodeTuple [sc P a,sc P b]]).length=_
  simp [encodeTuple_cons,encodeTuple_nil,sc,length_sc,length_grp,keyLen,pairLen,limbs2];omega
theorem setup_run (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (t : ℕ) (h : ZMod P.q) :
    (setup P t).M.run (P.elt h.val)=(Okamoto.drawPair P.q t).map fun ab =>
      input P (P.elt h.val) (OkamotoSampledFork.packet P v h ab) := by
  let H := P.elt h.val
  have len : H.length=P.width := ElGamalM.ElG.length_elt _
  have du := routing P.width [] (tuple [.input,.input]) H len
  have dup : (routeN P.width [] (tuple [.input,.input])).M.run H=PMF.pure (encodeTuple [H,H]) := by
    simpa [routeN,eval_tuple,eval] using du
  rw [setup,followed _ _ _ _ dup,first,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simp [encodeTuple_cons,encodeTuple_nil,limbs2,len];omega)]
  change ((OkamotoClosedKey.keygen P t).run (P.elt h.val)).map _=_
  rw [OkamotoClosedKey.law P t v h,PMF.map_comp]
  rfl
theorem collision (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h a b c d : ZMod P.q) (ne : b≠d) :
    let zw := encodeTuple [sc P c,sc P d]
    let key := OkamotoSampledFork.packet P v h (a,b)
    let gate := seq (route [pairLen P,keyLen P,P.width] (factors P)) (solve P v)
    gate.M.run (encodeTuple [zw,key,P.elt h.val])=PMF.pure (encodeTuple [sc P ((a-c)/(d-b))]) := by
  intro zw key gate
  let ws := [zw,key,P.elt h.val]
  have lx : zw.length=pairLen P := by simp [zw,pairLen,limbs2,encodeTuple_cons,encodeTuple_nil,sc,length_sc];omega
  have hkey := keySize P v h a b
  have hs : ws.map List.length=[pairLen P,keyLen P,P.width] := by simp [ws,lx,key,hkey,ElGamalM.ElG.length_elt]
  have routeLaw := route_run _ (factors P) ws hs
  have sec := secondField_eval ws 1 ((Okamoto.model P v h).vword ((Okamoto.model P v h).linear 0 (a,b))) (encodeTuple [sc P a,sc P b]) rfl
  have fst := firstField_eval ws 0 (sc P c) (sc P d) rfl
  have snd := secondField_eval ws 0 (sc P c) (sc P d) rfl
  have pk : ((Okamoto.model P v h).vword ((Okamoto.model P v h).linear 0 (a,b))).length=P.width := length_grp ..
  have ab : (encodeTuple [sc P a,sc P b]).length=pairLen P := by simp [pairLen,limbs2,encodeTuple_cons,encodeTuple_nil,sc,length_sc];omega
  rw [pk,ab] at sec
  simp only [sc,length_sc] at fst snd
  have z : eval id (encodeTuple ws) ws (factors P)=encodeTuple [sc P a,sc P b,sc P c,sc P d] := by
    have aa := firstField_eval [encodeTuple [sc P a,sc P b]] 0 (sc P a) (sc P b) rfl
    have bb := secondField_eval [encodeTuple [sc P a,sc P b]] 0 (sc P a) (sc P b) rfl
    simp only [firstField,secondField,eval,sc,length_sc,List.getElem?_cons_zero,Option.getD_some] at aa bb
    simp only [factors,eval_tuple,List.map_cons,List.map_nil,eval,sec,fst,snd,aa,bb,sc]
  exact (followed _ _ _ _ (routeLaw.trans (congrArg PMF.pure z))).trans (solve_run P v a b c d ne)
end Foundations.OkamotoClockedInverter
