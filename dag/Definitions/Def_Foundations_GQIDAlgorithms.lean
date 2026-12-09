import Definitions.Def_Foundations_GQIDVerifier
import Definitions.Def_Foundations_SubsetSumReplay
/-! # Key generation and the honest GQ prover on the ID interface
Key generation and commitment use independent calls to the bounded unit sampler.
The last prover move evaluates r times x to the challenge. Fixing a circuit's
coin input to false preserves each point-mass output and its exact machine cost. -/
namespace Foundations.GQIDAlgorithms
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GQTape RSAHashStages RSAHashWires ShamirRoot SigmaShares
abbrev W := List Bool
def fixed (A : Machine) : Machine := { A with machine := {A.machine with tr := fun q a w o _ => A.machine.tr q a w o false} }
theorem fixed_det (A : Machine) : (fixed A).Deterministic := fun _ _ _ _ => rfl
theorem fixed_cost (A : Machine) : (fixed A).cost=A.cost := rfl
theorem fixed_run (A : Machine) (x y : W) (h : A.run x=PMF.pure y) : (fixed A).run x=PMF.pure y := by
  have play (bs : W) (c : MultiTapeMachine.Config A.tapes Bool (Fin A.states) (Fin 0) x) :
      SubsetSumReplay.play (fixed A).machine bs c=SubsetSumReplay.play A.machine (List.replicate bs.length false) c := by
    induction bs generalizing c with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.length_cons,List.replicate_succ,SubsetSumReplay.play,List.foldl_cons] at *
      exact ih (SubsetSumReplay.step A.machine false c)
  let bs := List.replicate A.time false
  have inLaw : SubsetSumReplay.output A bs x∈(A.run x).support := by
    rw [SubsetSumReplay.average,PMF.mem_support_map_iff]
    exact ⟨bs,BitString.mem_support_uniformList_iff.mpr (by simp [bs]),rfl⟩
  rw [h,PMF.mem_support_pure_iff] at inLaw
  rw [SubsetSumReplay.average]
  apply SchnorrID.map_eq_pure_of_const
  intro coins hc
  have len := BitString.length_of_mem_support_uniformList hc
  change coins.length=A.time at len
  unfold SubsetSumReplay.output
  have e := congrArg (fun q : MultiTapeMachine.Config A.tapes Bool (Fin A.states) (Fin 0) x => q.tapes.output) (play coins (A.machine.initialConfig x))
  rw [len] at e
  exact e.trans inLaw

noncomputable def generate (P k n e s : ℕ) (lens : List ℕ) :=
  ShamirRoot.seq (route (P::lens) (tuple [.literal (toBits (k+1) n),.literal (toBits (k+1) e)]))
    (GQTape.commit k (k+1) s)
theorem gen_run (pw : W) (k n e s : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^(k+1)) (he : e<2^(k+1))
    (ws : List W) : (generate pw.length k n e s (ws.map List.length)).M.run (encodeTuple (pw::ws))=
    (GQSample.coins (k+1) s n).map (fun r => encodeTuple [word (k+1) (r^e),word (k+1) r]) := by
  have rt := route_run (pw.length::ws.map List.length) (tuple [.literal (toBits (k+1) n),.literal (toBits (k+1) e)]) (pw::ws) rfl
  rw [generate,followed _ _ _ _ rt]
  simpa only [eval_tuple,List.map_cons,List.map_nil,eval,List.map_id] using commit_run k (k+1) s n e hn hw he
def responseArg (w n : ℕ) := tuple [.literal (toBits w n),.reg 2,.reg 1,.reg 3]
noncomputable def respond (P w h n : ℕ) :=
  ShamirRoot.seq (route [P,w,w,h] (responseArg w n))
    (ShamirRoot.seq (powStage w h) (routeN w [] (tuple [.input])))
theorem response_run (pw : W) (w h n : ℕ) [NeZero n] (hw : n<2^w) (x r : U n) (c : W) (hc : c.length=h) :
    (respond pw.length w h n).M.run (encodeTuple [pw,word w x,word w r,c])=
      PMF.pure (encodeTuple [word w (r*x^(val c))]) := by
  have rt := route_run [pw.length,w,w,h] (responseArg w n) [pw,word w x,word w r,c] (by simp [word,hc])
  have pow := pow_run w h n hw r x (val c) (hc ▸ val_lt c)
  have bits : toBits h (val c)=c := hc ▸ toBits_val c
  rw [bits] at pow
  have arg : (powStage w h).M.run (eval id (encodeTuple [pw,word w x,word w r,c]) [pw,word w x,word w r,c] (responseArg w n))=PMF.pure (word w (r*x^(val c))) := by
    simpa [responseArg,eval,hc] using pow
  rw [respond,followed _ _ _ _ rt,followed _ _ _ _ arg]
  simpa [routeN,eval] using routing w [] (tuple [.input]) (word w (r*x^(val c))) (by simp [word])
end Foundations.GQIDAlgorithms
