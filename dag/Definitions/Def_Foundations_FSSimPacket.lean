import Definitions.Def_Foundations_FSStableBranches
import Definitions.Def_Foundations_FSPostTape
import Definitions.Def_Foundations_ConversationQueueCost

/-! # Native sampler for a simulated Fiat–Shamir signing-bank entry in the ROM
The tape draws the challenge itself and invokes the protocol's actual simulator
on the public statement. Its output retains the challenge next to the raw
simulator response, including when the implementation returns malformed data. -/
namespace Foundations.FSSimPacket
open SigabaNeo Cslib Turing SigabaNeo.Tape SigabaNeo.Tape.Prog ROM ElGamalM GlueP GGMHM
open SigmaProtocol FSSignatureReplay
def room (n : ℕ) := 32*(n+1)
def code (n : ℕ) : Prog 42 := .prim (.copy 3 38) ⨾ frmL 4 (room n) [1,2,3] ⨾ frmL 41 (room n) [4,38]
theorem shape (n : ℕ) : (code n).LoopFree ∧ (code n).CoinFree := by
  have a := cf_frmL (4 : Fin 42) (room n) [1,2,3];have b := cf_frmL (41 : Fin 42) (room n) [4,38]
  simp only [CoinFree] at *
  simp [code,LoopFree,coinFreeB,lf_frmL,a,b]
noncomputable def headM (n ℓ : ℕ) := parseCM [1,2] ℓ (code n) (room n) (room n)
def arg (w y c : Word) := encodeTuple [encodeTuple [w,y,c],c]

theorem prepare (n ℓ : ℕ) (w y : Word) (hw : w.length≤n) (hy : y.length≤n) (hℓ : ℓ≤n) :
    (headM n ℓ).run (encodeTuple [w,y])=(uniformWord ℓ).map (arg w y) := by
  rw [headM,run_parseCM _ (by unfold Reserved;decide) _ _ (shape n).1 (shape n).2 _ _ _ rfl
    (by simp [room];omega) (by simp [room,encodeTuple_cons,encodeTuple_nil];omega)]
  apply Probability.PMF.map_congr_on_support
  intro c hc
  have hl := BitString.length_of_mem_support_uniformList hc
  simp only [code,run_seq,run_prim]
  rw [run_frmL_full 4 (room n) [1,2,3] _ (by decide) (by decide) (by
    simp [Prim.apply,ld,updApp,Function.update_apply,room];omega)]
  rw [run_frmL_full 41 (room n) [4,38] _ (by decide) (by decide) (by
    simp [clrL,Prim.apply,ld,updApp,Function.update_apply,room,encodeTuple_cons,encodeTuple_nil];omega)]
  simp [arg,clrL,Prim.apply,ld,updApp,Function.update_apply]

noncomputable def sampler (M : Machine) (n ℓ : ℕ) := (headM n ℓ).andThenLin (Carry.onFirst M (room n))
noncomputable def read (p : SigmaProtocol.Params) (v : Word) : Sample p :=
  let xs := decodeTuple 2 v
  let tz := decodeTuple 2 (xs.getD 0 [])
  (tz.getD 0 [],fun i => (xs.getD 1 []).getD i.val false,tz.getD 1 [])

private theorem compose (A K : Machine) (x : Word) (μ : PMF Word) (pre : Word → Word)
    (out : Word → PMF Word) (hA : A.run x=μ.map pre)
    (hK : ∀ c ∈ μ.support,K.run (pre c)=out c) :
    (A.andThenLin K).run x=μ.bind out := by
  rw [Machine.run_andThenLin,hA,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  exact hK

private theorem held (M : Machine) (n : ℕ) (w y c : Word) (fit : (arg w y c).length≤room n) :
    (Carry.onFirst M (room n)).run (arg w y c)=
      (M.run (encodeTuple [w,y,c])).map (fun r => encodeTuple [r,c]) :=
  Carry.run_onFirst M (room n) (encodeTuple [w,y,c]) (encodeTuple [c]) fit

theorem rawLaw (M : Machine) (n ℓ : ℕ) (w y : Word) (hw : w.length≤n) (hy : y.length≤n) (hℓ : ℓ≤n) :
    (sampler M n ℓ).run (encodeTuple [w,y]) =
    (uniformWord ℓ).bind (fun c => (M.run (encodeTuple [w,y,c])).map (fun r => encodeTuple [r,c])) := by
  apply compose (headM n ℓ) (Carry.onFirst M (room n)) _ _ (arg w y) _ (prepare n ℓ w y hw hy hℓ)
  intro c hc
  apply held
  have hl := BitString.length_of_mem_support_uniformList hc
  simp [arg,encodeTuple_cons,encodeTuple_nil,room];omega

theorem law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (n : ℕ)
    (hw : (SigmaProtocol.paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hl : p.chalLen≤n) :
    ((sampler (I.machine Alg.simulate) n p.chalLen).run (encodeTuple [SigmaProtocol.paramsWord R p,R.encY y])).map (read p) =
      FSForgeExtraction.simSource p I y := by
  rw [rawLaw _ _ _ _ _ hw hy hl,PMF.map_bind]
  unfold FSForgeExtraction.simSource uniformWord BitString.uniformList
  rw [PMF.bind_map]
  apply congrArg (PMF.bind _);funext c
  simp only [Function.comp_apply,PMF.map_comp]
  unfold simulate out2 SigabaNeo.Impl.run
  simp only [PMF.map_comp]
  apply congrArg (fun f => PMF.map f _);funext raw
  have eq := decodeTuple_encodeTuple [raw,List.ofFn c]
  change decodeTuple 2 _=_ at eq
  have hc : (fun i : Fin p.chalLen => (List.ofFn c).getD i.val false)=c := by funext i;simp [List.getD]
  change read p (encodeTuple [raw,List.ofFn c]) =
    ((decodeTuple 2 raw).getD 0 [],c,(decodeTuple 2 raw).getD 1 [])
  unfold read
  rw [eq]
  exact congrArg (fun v => ((decodeTuple 2 raw).getD 0 [],v,(decodeTuple 2 raw).getD 1 [])) hc
end Foundations.FSSimPacket
