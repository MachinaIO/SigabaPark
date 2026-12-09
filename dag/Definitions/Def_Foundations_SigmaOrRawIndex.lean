import Definitions.Def_Foundations_SigmaOrRawCount
import Definitions.Def_Foundations_SigmaOrRawResponse

/-! Form the capped unary handle and preserve the complete phase-tagged state
on the raw two-field input used by the five-channel installer. -/
namespace Foundations.SigmaOrRawIndex
open SigmaActiveFiveGame (pack tag)
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM ElGamalM MerkleBounds ShamirRoot IDHostCircuit
structure Args where
  N : ℕ
  T : ℕ
  rq : W
def size (i : Args) := i.N+i.T+i.rq.length
def domain : Input Args size where
  D := fun i => {w : W // w.length ≤ i.N}
  word := fun _ x => x.val
  cap := Args.N
  fits := fun _ x => x.property
  poly := linear (by intro i;unfold size;omega)
noncomputable def dropPhase (u : Wire domain) : Wire domain :=
  let P : Prog 42 := .prim (.tail 0) ⨾ .prim (.copy 41 0)
  u.feed (fun i => ⟨pM P (u.gate i).bound,_,cost_pM_le _ (show P.LoopFree from ⟨trivial,trivial⟩) _⟩)
    (fun i x => (u.value i x).tail)
    (by intro i x
        have h : P.CoinFree := rfl
        rw [run_pM_law _ (show P.LoopFree from ⟨trivial,trivial⟩) _ _ (u.fits ..),law_eq_run_of_coinFree _ h,PMF.pure_map]
        simp [P,run_seq,run_prim,Prim.apply,inputStore])
    (by have h := u.cost
        simp only [P,pcount]
        with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow)
noncomputable def request : Wire domain where
  value i _ := i.rq
  gate i := ⟨pM (putW 41 i.rq) i.N,_,cost_pM_le _ (loopFree_putW ..) _⟩
  run := by intro i x;change (pM (putW 41 i.rq) i.N).run x.val=_;rw [run_pM_law _ (loopFree_putW ..) _ _ x.property,law_eq_run_of_coinFree _ (coinFree_putW ..),PMF.pure_map,run_putW];simp [inputStore]
  cost := by
    have n : Poly size Args.N := linear (by intro i;unfold size;omega)
    have q : Poly size (fun i => i.rq.length) := linear (by intro i;unfold size;omega)
    simp only [pcount_putW]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.mul | apply Poly.add | apply Poly.pow
noncomputable def state := (root domain).atField 0
noncomputable def bank := dropPhase state
noncomputable def index (i : Args) := seq (bank.gate i) (SigmaOrRawCount.stage (bank.gate i).bound i.T)
noncomputable def rest (i : Args) := IDHostPacket.pair i.N (index i) (state.gate i)
noncomputable def first (i : Args) := IDHostPacket.pair i.N (request.gate i) (rest i)
theorem law (i : Args) (b : Bool) (s : SigmaActiveFiveGame.Bank) (q : W)
    (fit : (encodeTuple [b::SigmaActiveFiveGame.pack s,q]).length ≤ i.N) :
    (first i).M.run (encodeTuple [b::SigmaActiveFiveGame.pack s,q])=
      PMF.pure (encodeTuple [i.rq,encodeTuple [unary (min i.T s.length),b::SigmaActiveFiveGame.pack s]]) := by
  let raw := encodeTuple [b::SigmaActiveFiveGame.pack s,q]
  let x : domain.D i := ⟨raw,fit⟩
  have es : state.value i x=b::SigmaActiveFiveGame.pack s := by
    rw [state,value_at];exact nth_tuple .. |>.trans (by rfl)
  have eb : bank.value i x=SigmaActiveFiveGame.pack s := congrArg List.tail es
  have hbank := bank.fits i x
  rw [eb] at hbank
  have bk : (bank.gate i).M.run raw=PMF.pure (pack s) := (bank.run i x).trans (congrArg PMF.pure eb)
  have ei : (index i).M.run raw=PMF.pure (unary (min i.T s.length)) := by
    refine (followed (bank.gate i) (SigmaOrRawCount.stage (bank.gate i).bound i.T) raw _ bk).trans ?_
    simpa [pack] using SigmaOrRawCount.law (bank.gate i).bound i.T (s.map tag) hbank
  have rq : (request.gate i).M.run raw=PMF.pure i.rq := request.run i x
  have st : (state.gate i).M.run raw=PMF.pure (b::pack s) := (state.run i x).trans (congrArg PMF.pure es)
  have rr := IDHostPacket.pair_run i.N (index i) (state.gate i) raw fit
  rw [ei,PMF.pure_bind,st,PMF.pure_map] at rr
  have ff := IDHostPacket.pair_run i.N (request.gate i) (rest i) raw fit
  change (rest i).M.run raw=_ at rr
  rw [rq,PMF.pure_bind,rr,PMF.pure_map] at ff
  exact ff
end Foundations.SigmaOrRawIndex
