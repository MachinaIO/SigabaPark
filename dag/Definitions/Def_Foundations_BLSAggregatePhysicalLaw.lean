import Definitions.Def_Foundations_BLSAggregateDriverLemmas
namespace Foundations.BLSClosedAggregate
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient
open BLSAggregateHost (ops read count dict cap packet physical)
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
theorem physicalLaw (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)) (bound : ∀ i,(code i).length≤L)
    (pk : Key P) (a b : Scalar P) (x : Word) (s : ℕ × BLSAggregatePublic.S (I:=I) P)
    (hx : x.length≤read P) (initial : BLSAggregateHost.inv P A.time s) :
    let r := stages P code K R T pop Q t L M A
    let E := BLSAggregateHost.E P code a b pk x Q
    let c := BLSClosedDriver.core r A
    (c.andThenLin ((LamportPostU.unpack c.time).andThenLin r.finish)).run (E s) =
      (A.runWith (BLSAggregateHost.guarded P code pop Q t pk a b) x s).bind (fun z => r.finish.run (encodeTuple [z.1,E z.2])) := by
  let r := stages P code K R T pop Q t L M A
  let E := BLSAggregateHost.E P code a b pk x Q
  let g := A.time
  let ok := BLSAggregateHost.inv (I:=I) P g
  let O := BLSAggregateHost.O P code pop Q t pk a b x
  have localLaw (o q st) (hq : q.length≤(QFetchU.machine [] r.readLen A).time) (h : ok st) :=
    BLSAggregateHost.local_law P code K R pop Q t L g pk a b x (o,q) st bound hx (by change q.length≤0+(A.time+1) at hq;simpa [g] using hq) h
  have stable (o q st) (hq : q.length≤(QFetchU.machine [] r.readLen A).time) (h : ok st) (y) (hy : y∈(O (o,q) st).support) :
      ok y.2 ∧ y.1.length≤r.replyLen := by
    have yes := BLSAggregateHost.stable P code pop Q t g pk a b x (o,q) st h y hy
    let wire := encodeTuple [y.1,E y.2]
    have mem : wire∈((r.ports o).run (encodeTuple [q,E st])).support := by
      rw [show (r.ports o).run _ = _ from localLaw o q st hq h]
      exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
    have fits := MLoop.length_le_time_of_mem_run (r.ports o) _ wire mem
    have each := Finset.single_le_sum (f:=fun o => (r.ports o).time) (fun j _ => Nat.zero_le _) (Finset.mem_univ o)
    exact ⟨yes,((Cascade.PacketRoute.field_len _ _ List.mem_cons_self).trans fits).trans each⟩
  have exec := isolated r A s E ok O initial (fun st h => (BLSAggregateHost.fits P code Q L g a b pk x st bound hx h).2)
    localLaw stable (by intro z hz;simp only [O,BLSAggregateHost.O,Fin.lastCases_last,PMF.mem_support_pure_iff] at hz;subst z;exact hx)
  simp only [O,BLSAggregateHost.O,Fin.lastCases_last,Fin.lastCases_castSucc,PMF.pure_bind] at exec
  exact exec
end Foundations.BLSClosedAggregate
