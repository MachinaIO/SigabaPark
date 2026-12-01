import Definitions.Def_Foundations_AKECAExtraction
import Definitions.Def_Foundations_SigChallengeIDPublicGame
import Definitions.Def_Foundations_SigChallengeIDPublicCost

/-! # Native AKE certificate authority signing and verification ports
The host installs the challenger header, forwards signing requests to the
single external channel, and evaluates the actual public CA machine locally.
The forgery law keeps the signing history through terminal verification and
charges the concrete host a polynomial in the client and primitive costs.
-/
namespace Foundations.AKENativeCA
open SigabaNeo Cslib AKEPartner AKEOneFlows
open Turing.MultiTapeTM (frame)

def header (g : Config) (pk : W) := encodeTuple [Signature.paramsWord g.a,pk]
noncomputable def cap (g : Config) := 2*((Signature.paramsWord g.a).length+(g.CA.machine Signature.Alg.keyGen).time)+2
noncomputable def ports (g : Config) (pk sk : W) :=
  SigChallengeIDPublicMachine.channels (Signature.signOracle g.a g.CA none sk) (g.CA.machine Signature.Alg.verify)
    (header g pk) (g.CA.machine Signature.Alg.sign).time

noncomputable def machine (g : Config) (B : Machine 2) :=
  let pw := Signature.paramsWord g.a
  SigChallengeIDPublicMachine.machine (g.CA.machine Signature.Alg.verify) pw (frame pw).length (cap g)
    (g.CA.machine Signature.Alg.sign).time B

theorem signing (g : Config) (pk sk m : W) (book : List (W × W)) :
    ports g pk sk (0,m) book=Signature.signOracle g.a g.CA none sk (0,m) book := by
  unfold ports SigChallengeIDPublicMachine.channels
  simp only [ite_true]
  unfold Signature.signOracle
  split
  · rw [PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    intro s hs
    simp [Function.comp_def,List.take_of_length_le (SigChallengeIDSigningRelay.sig_len g.a g.CA sk m s hs)]
  · simp

theorem verifying (g : Config) (pk sk : W) (c : Cert) (book : List (W × W)) :
    ports g pk sk (1,encodeTuple [payload c.owner,c.stamp]) book =
      (check g pk c).map (fun w => (encBit (w==[true]),book)) := by
  simp (config:={decide:=true}) only [ports,SigChallengeIDPublicMachine.channels,ite_false]
  rw [check,Signature.verify,Glue.out1_eq_map _ _ rfl,PMF.map_comp]
  simp only [header,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,
    List.append_nil,List.append_assoc]
  apply Probability.PMF.map_congr_on_support
  intro w _
  exact Prod.ext (SigChallengeIDPublicPort.accepts w) rfl

theorem keyed (g : Config) (B : Machine 2) (pk sk : W)
    (hk : (pk,sk)∈(Signature.keyGen g.a g.CA).support) :
    (machine g B).runWith (Signature.signOracle g.a g.CA none sk) (header g pk) []=
      B.runWith (ports g pk sk) (header g pk) [] := by
  have width : pk.length≤(g.CA.machine Signature.Alg.keyGen).time := (SigChallengeID.sig_sizes g.a g.CA _ hk).1
  have fits : (header g pk).length≤cap g := by simp [header,cap,GGM.length_encodeTuple'];omega
  have field : (frame pk).length≤cap g := by simp [cap];omega
  rw [machine,SigChallengeIDPublicMachine.run _ _ _ _ _ _ _ _ _ fits]
  simp only [header,SigChallengeIDPublicMachine.supported _ _ _ _ field,ports]

noncomputable def game (g : Config) (B : Machine 2) :=
  (Signature.keyGen g.a g.CA).bind fun k =>
    (B.runWith (ports g k.1 k.2) (header g k.1) []).bind (AKECATerminal.terminal g k.1)

theorem forgery (g : Config) (B : Machine 2) :
    Signature.forgeExp g.a g.CA none (machine g B)=game g B := by
  unfold Signature.forgeExp game
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨pk,sk⟩ hk
  change ((machine g B).runWith _ (header g pk) []).bind _=_
  rw [keyed g B pk sk hk]
  rfl

noncomputable def budget (g : Config) (B : Machine 2) :=
  let pw := Signature.paramsWord g.a
  let V := cap g
  let L := (g.CA.machine Signature.Alg.sign).time
  let M := (g.CA.machine Signature.Alg.verify).cost
  let D := SigChallengeIDPublicMachine.driver B V
  let C := SigChallengeIDPublicCost.count pw (frame pw).length V D.time L M
  let Y := 2+L+6*SigChallengeIDPublicCost.unitBound C+3^45*M^2
  HashSignS.factK 3 1 1*Y^20*((2*V+39)*(2*(B.time+2)^2*B.cost))

theorem security (g : Config) (B : Machine 2) (secure : Signature.Secure g.a g.CA) :
    (2:ℝ)^g.a.secBits * prob (game g B) (Signature.Wins g.a) ≤ budget g B := by
  have h := secure (machine g B)
  rw [forgery] at h
  apply h.trans
  exact_mod_cast SigChallengeIDPublicCost.cost _ _ _ _ _ _

end Foundations.AKENativeCA
