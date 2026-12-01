import Definitions.Def_Foundations_OkamotoSessionFork
import Definitions.Def_Foundations_SigmaOrRawGuard

set_option maxRecDepth 8192
namespace Foundations.OkamotoSessionReply
open SigabaNeo Cslib DLog IDHostCircuit ShamirRoot
open SigmaOrRawFields (domain)
abbrev Word := List Bool
noncomputable def flatten : Wire domain := ((root domain).atField 0).cat (((root domain).atField 1).frame)
theorem join (N : ℕ) (st c : Word) (fits : (encodeTuple [st,c]).length≤N) :
    (flatten.gate N).M.run (encodeTuple [st,c])=PMF.pure (st++Turing.MultiTapeTM.frame c) := by
  let x : domain.D N := ⟨_,fits⟩
  apply (flatten.run N x).trans
  apply congrArg PMF.pure
  change _++_=_
  simp only [value_at,frame_value]
  simp [root,x,domain,nth_tuple,List.getD]
def dummy (P : ZpParams) := List.replicate P.width false
noncomputable def arithmetic (P : ZpParams) (p : SigmaProtocol.Params) := Okamoto.Scalar.machineResp P p (dummy P)
theorem base_independent (P : ZpParams) (p : SigmaProtocol.Params) (H : Word) (len : H.length=P.width) :
    arithmetic P p=Okamoto.Scalar.machineResp P p H := by
  unfold arithmetic Okamoto.Scalar.machineResp Okamoto.Scalar.setupResp Okamoto.Scalar.cap
  rw [Okamoto.Sim.prefix_eq P p len,Okamoto.Sim.prefix_eq P p (show (dummy P).length=P.width by simp [dummy])]
noncomputable def stage (P : ZpParams) (p : SigmaProtocol.Params) (N : ℕ) :=
  seq (flatten.gate N) (SigmaOrRawGuard.stage (flatten.gate N).bound p.chalLen (arithmetic P p))
def pre (P : ZpParams) (p : SigmaProtocol.Params) (H Y : Word) (a b : ZMod P.q) :=
  encodeTuple [Okamoto.Sim.paramWord P p H,Okamoto.Scalar.pair P a b,Y]
def saved (P : ZpParams) (p : SigmaProtocol.Params) (H Y : Word) (a b u v : ZMod P.q) :=
  pre P p H Y a b++Turing.MultiTapeTM.frame (Okamoto.Scalar.pair P u v)
theorem run (P : ZpParams) (vP : P.Valid) (p : SigmaProtocol.Params) (hq : 2^p.chalLen≤P.q)
    (N : ℕ) (H Y c : Word) (hH : H.length=P.width) (hY : Y.length=P.width) (a b u v : ZMod P.q)
    (fits : (encodeTuple [saved P p H Y a b u v,c]).length≤N) :
    (stage P p N).M.run (encodeTuple [saved P p H Y a b u v,c])=PMF.pure (encodeTuple
      [if c.length=p.chalLen then Okamoto.Scalar.pair P (u+a*LinearSigma.challenge P.q c) (v+b*LinearSigma.challenge P.q c) else []]) := by
  let hdr := Okamoto.Sim.paramWord P p H
  let sk := Okamoto.Scalar.pair P a b
  let st := Okamoto.Scalar.pair P u v
  have prep := join N (saved P p H Y a b u v) c fits
  have word : saved P p H Y a b u v++Turing.MultiTapeTM.frame c=encodeTuple [hdr,sk,Y,st,c] := by
    simp [saved,pre,hdr,sk,st,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,List.append_assoc]
  rw [word] at prep
  rw [stage,followed _ _ _ _ prep,SigmaOrRawGuard.run (flatten.gate N).bound p.chalLen _ hdr sk Y st c
    (IDHostPacket.size_of_support _ _ _ (by rw [prep];simp))]
  by_cases legal : c.length=p.chalLen
  · rw [if_pos legal,if_pos legal,base_independent P p H hH]
    exact Okamoto.Scalar.out_Resp P p vP hq H Y hY a b u v c legal
  · simp [legal]
end Foundations.OkamotoSessionReply
