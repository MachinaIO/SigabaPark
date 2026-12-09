import Definitions.Def_Foundations_BLSAggregateTerminalBound
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
theorem guardedBound (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) (bound : ∀ i,(code i).length≤L)
    (hq : M<P.val.q) (pk : Key P) (a b : Scalar P) (x : Word) (tab : BLSAggregateSample.Dict (I:=I) P)
    (hx : x.length≤read P) (initial : BLSAggregateHost.inv P A.time (A.time,[],tab)) (S : Set Word) (reject : []∉S) :
    accepted ((A.runWith (BLSAggregatePublic.oracle P code pop Q t pk a b) x ([],tab)).bind (fun o =>
      (ProbOracleComp.runWith (memoize (fun _ : Idx P I => BLSBoundedReduction.entries P Q t)) (last P code pop M pk o.1) o.2.2).bind (fun r => output P pop T r.1))) S ≤
    accepted ((A.runWith (BLSAggregateHost.guarded P code pop Q t pk a b) x (A.time,[],tab)).bind (fun z =>
      (stages P code K R T pop Q t L M A).finish.run (encodeTuple [z.1,BLSAggregateHost.E P code a b pk x Q z.2]))) S := by
  let g := A.time
  let s := (g,(([] : List I),tab))
  let ok := BLSAggregateHost.inv (I:=I) P g
  let F := BLSAggregateHost.guarded P code pop Q t pk a b
  let G := BLSAggregatePublic.oracle P code pop Q t pk a b
  have erase := BLSFuel.run G (fun _ => []) (Turing.MultiTapePTM.query_bounds_runOracle A.machine g x).1 g (([],tab) : BLSAggregatePublic.S P) le_rfl
  change (A.runWith F x s).map BLSFuel.project=A.runWith G x ([],tab) at erase
  dsimp only [G] at erase
  rw [←erase,PMF.bind_map]
  apply bind_le (A.runWith F x s)
  intro z hz
  have cast (o : Fin (ops pop)) (w : Word) : BLSAggregateHost.O P code pop Q t pk a b x (o.castSucc,w) =
      BLSAggregateHost.guarded P code pop Q t pk a b (o,w) := by
    simp only [BLSAggregateHost.O,Fin.lastCases_castSucc]
  have hs := ProbOracleComp.runWith_invariant F ok (fun j st h y st' hy => by
    have H := BLSAggregateHost.stable P code pop Q t g pk a b x (j.1.castSucc,j.2) st h (y,st') (by erw [cast j.1 j.2];exact hy)
    exact H) _ s initial z.1 z.2 hz
  have hw := Turing.MultiTapePTM.length_output_runOracle_le A.machine F g x z.1 s z.2 hz
  simp only [Function.comp_apply,BLSFuel.project]
  rw [terminalLaw P code T pop Q t M pk z.1 z.2.2.2]
  exact postBound P code K R T pop Q t L M A bound hq pk a b x z.1 z.2 hx hw hs S reject

end Foundations.BLSClosedAggregate
