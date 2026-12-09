import Definitions.Def_Foundations_SigmaOrRawChallenge
import Definitions.Def_Foundations_SigmaOrRawLive

set_option maxHeartbeats 600000
namespace Foundations.SigmaOrRawGuard
open SigabaNeo Cslib MerkleBounds ShamirRoot IDHostCircuit
open SigmaOrRawFields (domain)
abbrev Word := List Bool
noncomputable def chal := (root domain).atField 4
noncomputable def pair (N : ℕ) (M : Machine) := IDHostPacket.pair N (SigmaParallel.stage M) (chal.gate N)
noncomputable def stage (N h : ℕ) (M : Machine) := seq (pair N M) (SigmaOrRawChallenge.stage (pair N M).bound h)
private theorem pair_run (N : ℕ) (M : Machine) (C : Stage) (req c : Word) (fit : req.length≤N)
    (cv : C.M.run req=PMF.pure c) :
    (IDHostPacket.pair N (SigmaParallel.stage M) C).M.run req=(M.run req).map (fun z => encodeTuple [z,c]) := by
  rw [IDHostPacket.pair_run _ _ _ _ fit,cv]
  simp only [SigmaParallel.stage,PMF.pure_map]
  exact PMF.bind_pure_comp _ _
private theorem after (p : Stage) (h : ℕ) (req c : Word) (D : PMF Word)
    (paired : p.M.run req=D.map (fun z => encodeTuple [z,c])) :
    (seq p (SigmaOrRawChallenge.stage p.bound h)).M.run req=if c.length=h then D else PMF.pure (encodeTuple [[]]) := by
  refine (Machine.run_andThenLin p.M (SigmaOrRawChallenge.stage p.bound h).M req).trans ?_
  refine (congrArg (fun D : PMF Word => D.bind (SigmaOrRawChallenge.stage p.bound h).M.run) paired).trans ?_
  rw [PMF.bind_map]
  let f := fun z : Word => if c.length=h then z else encodeTuple [[]]
  have eq : (D.bind fun z => (SigmaOrRawChallenge.stage p.bound h).M.run (encodeTuple [z,c]))=D.map f := by
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    exact SigmaOrRawChallenge.law _ _ _ _ (IDHostPacket.size_of_support p req _ (by rw [paired];exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩))
  change (D.bind fun z => (SigmaOrRawChallenge.stage p.bound h).M.run (encodeTuple [z,c]))=_
  refine eq.trans ?_
  by_cases len : c.length=h
  · have fe : f=id := by funext z; simp only [f,len,ite_true,id_eq]
    rw [fe,PMF.map_id,if_pos len]
  · simp [f,len,PMF.map_const,Function.const_def]
theorem run (N h : ℕ) (M : Machine) (header w y st c : Word)
    (fit : (encodeTuple [header,w,y,st,c]).length≤N) :
    (stage N h M).M.run (encodeTuple [header,w,y,st,c])=
      if c.length=h then M.run (encodeTuple [header,w,y,st,c]) else PMF.pure (encodeTuple [[]]) := by
  let req := encodeTuple [header,w,y,st,c]
  let x : domain.D N := ⟨req,fit⟩
  have value : chal.value N x=c := by
    rw [chal,value_at];exact (nth_tuple ..).trans (by rfl)
  have cv : (chal.gate N).M.run req=PMF.pure c := (chal.run N x).trans (congrArg PMF.pure value)
  let p := pair N M
  have paired := pair_run N M (chal.gate N) req c fit cv
  exact after p h req c (M.run req) paired
theorem price {I : Type} {z n h : I → ℕ} (M : I → Machine) (a : Poly z n) (b : Poly z h)
    (m : Poly z (fun i => (M i).cost)) : Poly z (fun i => (stage (n i) (h i) (M i)).bound) := by
  let p := fun i => pair (n i) (M i)
  have ch := SigmaOrRawWireClock.eval (z:=z) chal n a
  have pp : Poly z (fun i => (p i).bound) := SigmaOrRawPairCost.pair (f:=fun i => SigmaParallel.stage (M i)) (g:=fun i => chal.gate (n i)) a m ch
  have cnt : Poly z (fun i => (SigmaOrRawChallenge.check (h i)).pcount) :=
    (b.add (MerkleBounds.const 16)).of_le (fun i => SigmaOrRawChallenge.count _)
  have last : Poly z (fun i => (SigmaOrRawChallenge.stage (p i).bound (h i)).bound) := by
    simp only [SigmaOrRawChallenge.stage,List.length_cons,List.length_nil]
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  exact GQCost.sqStage (a:=p) (b:=fun i => SigmaOrRawChallenge.stage (p i).bound (h i)) pp last
end Foundations.SigmaOrRawGuard
