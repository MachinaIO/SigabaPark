import Definitions.Def_Foundations_PKE_HybridBootstrap
import Definitions.Def_Foundations_ThresholdGSFlatRelayCost
import Definitions.Def_Foundations_ThresholdGSFlatSession
import Definitions.Def_Foundations_ThresholdGSFlatCost

/-! A two-channel GS oracle reduction using a single inlined machine.
Ordinary decryption responses encode the public ciphertext base alongside
the success bit and group answer; this also fixes a canonical invalid reply.
The adversary can submit arbitrary words on either port. -/
set_option maxHeartbeats 1000000
namespace Foundations.ThresholdGSOracleTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ElGamalM GGMHM GlueP RSAHashWires RSAHashStages ShamirRoot
open ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing ThresholdGSFlatRelay
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

def copyAnswer : Prog 42 := .prim (.copy 41 1)
noncomputable def extract (D : ℕ) := parseM [1,2] copyAnswer (D+1) (4*D+2)
theorem extract_run (D : ℕ) (a c : W) (ha : a.length≤D) (hc : c.length≤D) :
    (extract D).run (encodeTuple [a,c])=PMF.pure a := by
  rw [extract,run_parseM _ (by unfold Reserved;decide) _ (by trivial : copyAnswer.LoopFree)
    (by rfl : copyAnswer.CoinFree) _ _ _ rfl (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  simp [copyAnswer,run_prim,Prim.apply,ld,updApp]
theorem extract_cost (D : ℕ) : (extract D).cost≤KM*(100*(D+1))^2 := by
  apply (cost_parseM_le _ (by trivial : copyAnswer.LoopFree) _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [copyAnswer,pcount];omega

def reply (w : ℕ) (v : H) (u : Option H) :=
  encodeTuple [encBit u.isSome,ThresholdRSAUnitTape.word w v.val,ThresholdRSAUnitTape.word w (u.getD 1).val]
def length (w : ℕ) := bytes [1,w,w]
theorem reply_len (w : ℕ) (v : H) (u : Option H) : (reply H w v u).length=length w := by
  rw [reply,enc_len];simp [length,encBit,ThresholdRSAUnitTape.word]

def attach (w b : ℕ) (ys : L → ZMod q) := tuple [.reg 0,.literal (toBits w P),.reg 1,.reg 2,
  .literal (PrimeShamirTapeSchemes.pack b (ys ∘ num))]
noncomputable def post (w b D : ℕ) (ys : L → ZMod q) : Processors := ![extract D,
  (extract D).andThenLin ((route [1,w,w] (attach (P:=P) L num w b ys)).M.andThenLin
    (ThresholdGSFlatSession.stage p L num w b _ (le_refl _)).M)]

theorem post_run (w b D : ℕ) (ys : L → ZMod q) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (v : H) (u : Option H) (c : W) (hc : c.length≤D) (hr : length w≤D) :
    (post (P:=P) p L num w b D ys 1).run (encodeTuple [reply H w v u,c])=
      PMF.pure (ThresholdGSVectorGame.serialize H w (fun i => u.map fun z => publicShares p L v z ys i)) := by
  let ws := [encBit u.isSome,ThresholdRSAUnitTape.word w v.val,ThresholdRSAUnitTape.word w (u.getD 1).val]
  have lens : ws.map List.length=[1,w,w] := by simp [ws,encBit,ThresholdRSAUnitTape.word]
  change (Machine.andThenLin _ _).run _=_
  rw [Machine.run_andThenLin,extract_run _ _ _ ((reply_len ..).le.trans hr) hc,PMF.pure_bind,Machine.run_andThenLin]
  change ((route _ _).M.run (encodeTuple ws)).bind _=_
  rw [route_run _ _ _ lens,PMF.pure_bind]
  simpa [ws,attach,RSAHashWires.eval,ThresholdGSFlatSession.ws] using ThresholdGSFlatSession.response H p L num w b _ (le_refl _) hw hn hb order v u ys

variable {τ : Type}
noncomputable def host (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Option H))
    (render : H → Option H → W) (u : Fin 2 × W) (s : τ) :=
  if u.1=0 then E u.2 s else (D u.2 s).map (fun r => (render r.1.1 r.1.2,r.2))

noncomputable def reduction (w b h : ℕ) (ys : L → ZMod q) (A : Machine 2) :=
  let lim := max h (length w)
  machine (post (P:=P) p L num w b (A.time+lim) ys) A lim

end Foundations.ThresholdGSOracleTape
