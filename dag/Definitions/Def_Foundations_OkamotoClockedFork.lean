import Definitions.Def_Foundations_OkamotoClockedCost

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Foundations.OkamotoClockedFork
open SigabaNeo Cslib DLog OkamotoClockedInverter SigmaActiveFiveFork MerkleBounds
open GQTape RSAHashStages RSAHashWires ShamirRoot SchnorrM SchnorrM.SchnorrImpl OkamotoCollisionTape
structure Config where
  P : ZpParams
  valid : P.Valid
  t : ℕ
  pass : SigmaActiveFiveFork.Args
noncomputable def inner (i : Config) := SigmaActiveFiveFork.inverter i.pass.p i.pass.v i.pass.N i.pass.L i.pass.h i.pass.w i.pass.A i.pass.E
noncomputable def machine (i : Config) := (stage i.P i.valid i.t (inner i)).M
def size (i : Config) := i.P.width+i.t+SigmaActiveFiveFork.size i.pass
theorem uniform : ∃ C d : ℕ,∀ i : Config,(machine i).cost≤C*(size i+1)^d := by
  have p : Poly size (fun i => i.P.width+i.t) := linear (by intro i;unfold size;omega)
  have s : Poly size (fun i => SigmaActiveFiveFork.size i.pass) := linear (by intro i;unfold size;omega)
  obtain ⟨V,m,hm⟩ := SigmaActiveFiveFork.uniform
  have ff : Poly size (fun i => (inner i).cost) :=
    (((MerkleBounds.const V).mul ((s.add (MerkleBounds.const 1)).pow m))).of_le (fun i => hm i.pass)
  obtain ⟨U,u,hu⟩ := OkamotoClockedCost.uniform
  exact (((MerkleBounds.const U).mul (((p.add ff).add (MerkleBounds.const 1)).pow u))).of_le
    (fun i => hu ⟨i.P,i.valid,i.t,inner i⟩)
noncomputable def post (P : ZpParams) (v : P.Valid) :=
  seq (route [pairLen P,keyLen P,P.width] (factors P)) (solve P v)
private theorem resumeFork (P : ZpParams) (v : P.Valid) (F : Machine) (key H : List Bool)
    (len : [key,H].map List.length=[keyLen P,P.width]) :
    ((fork P F).M.andThenLin (post P v).M).run (input P H key)=
      (F.run (input P H key)).bind fun out =>
        (post P v).M.run (encodeTuple [SigmaReplayFixedWidth.norm (pairLen P) out,key,H]) := by
  have keep := save_law [keyLen P,P.width] .input (SigmaParallel.stage (SigmaReplayFixedWidth.backend (pairLen P) F)) [key,H] len
  change (fork P F).M.run (input P H key)=((SigmaReplayFixedWidth.backend (pairLen P) F).run (input P H key)).map (fun z => encodeTuple [z,key,H]) at keep
  rw [SigmaReplayFixedWidth.run] at keep
  refine (Machine.run_andThenLin (fork P F).M (post P v).M (input P H key)).trans ?_
  refine (congrArg (fun D : PMF (List Bool) => D.bind (post P v).M.run) keep).trans ?_
  rw [PMF.bind_map,PMF.bind_map]
  rfl
theorem run (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (t : ℕ) (F : Machine) (h : ZMod P.q) :
    (stage P v t F).M.run (P.elt h.val)=(Okamoto.drawPair P.q t).bind fun ab =>
      let key := OkamotoSampledFork.packet P v h ab
      let H := P.elt h.val
      (F.run (input P H key)).bind fun out =>
        (post P v).M.run (encodeTuple [SigmaReplayFixedWidth.norm (pairLen P) out,key,H]) := by
  let K := (setup P t).M
  let E := (fork P F).M
  let Z := (post P v).M
  let H := P.elt h.val
  refine (Machine.run_andThenLin K (E.andThenLin Z) H).trans ?_
  refine (congrArg (fun D : PMF (List Bool) => D.bind (E.andThenLin Z).run) (setup_run P v t h)).trans ?_
  rw [PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext ab
  let key := OkamotoSampledFork.packet P v h ab
  have len : [key,H].map List.length=[keyLen P,P.width] := by
    simp only [key,H,List.map_cons,List.map_nil,keySize P v h ab.1 ab.2,ElGamalM.ElG.length_elt]
  simp only [Function.comp_apply]

  exact resumeFork P v F key H len
end Foundations.OkamotoClockedFork
