import Definitions.Def_Foundations_Yao_AuthRedBounds

/-! Polynomial clock and description bounds for the terminal reduction. -/
namespace Foundations.Yao.AuthRedTransportCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP GGMHM ElGamalM PrepWriter MerkleBounds
open AuthRedBounds

theorem recover {n : Args → ℕ} (hn : P n) : P (fun a => (AuthRedRecover.machine a.p a.κ a.j (n a)).cost) := by
  have bnw := hnw
  have binputs := hinputs
  have bκ := hκ
  have bsl := hsl
  have bspace := hspace
  have bbits := hbits
  have bgates := hgates
  have bcb := hcb

  let st := fun a : Args => AuthRedRecover.start a.p a.κ (n a)
  have hs : P (fun a => (st a).cost) := by
    have hw : P (fun a => pcount ((AuthRedRecover.packet a.p a.κ (n a)).code 0)) := by
      apply Poly.of_le _ (fun a : Args => (AuthRedRecover.packet a.p a.κ (n a)).count 0)
      simp only [AuthRedRecover.packet,AuthRedRecover.field,tuple,framed,cat,slice,lit,AuthRedQuery.dummy,
        Turing.MultiTapeTM.length_frame,List.length_replicate,List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
    apply Poly.of_le _ (fun a : Args => cost_parseM_le [1,2] (AuthRedRecover.cert a.p a.κ (n a)).1 (n a+1) (4*n a+2))
    simp only [AuthRedRecover.program,pcount,pcount_rdL,List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have ht := time hs
  have h1 : P (fun a => (PrepLoad.start false (st a).time).cost) := by
    apply Poly.of_le _ (fun a : Args => PrepLoad.cost_start false (st a).time);repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have h2 : P (fun a => (ClearMachine.machine a.p).cost) := by
    apply Poly.of_le _ (fun a : Args => ClearMachine.cost_machine a.p)
    unfold ClearMachine.bound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have h3 : P (fun a => 16*(st a).time+20) := by repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  let load := fun a : Args => PrepLoad.machine a.p false (st a).time
  have hload : P (fun a => (load a).cost) := comp h1 (carry h2 h3)
  have hlt := time hload
  have bank : P (fun a => (PrepBank.machine a.p a.κ a.j (load a).time).cost) := by
    apply Poly.of_le _ (fun a : Args => PrepBank.cost_machine a.p a.κ a.j (load a).time)
    unfold HybridLayout.blockWidth;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  exact comp hs (comp hload bank)

theorem route {n : Args → ℕ} (hn : P n) : P (fun a => (AuthRedRoute.machine a.p a.κ (n a)).cost) := by
  have bnw := hnw
  have bbits := hbits
  have boutputs := houtputs

  have start : P (fun a => (AuthRedRoute.start (n a)).cost) := by
    have hw : P (fun a => pcount ((AuthRedRoute.writer (n a)).code 0)) := by
      apply Poly.of_le _ (fun a : Args => (AuthRedRoute.writer (n a)).count 0)
      simp only [AuthRedRoute.writer,tuple,cat,framed,lit,slice,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
    apply Poly.of_le _ (fun a : Args => cost_parseM_le [1,2,3] (AuthRedRoute.cert (n a)).1 (n a+1) (n a))
    simp only [AuthRedRoute.code,pcount,pcount_rdL,List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have R : P (fun a => (OutputRoute.machine (PrepBank.bits a.p a.κ) (nW a.p) a.p.outputs).cost) := by
    apply Poly.of_le _ (fun a : Args => OutputRoute.cost_machine (PrepBank.bits a.p a.κ) (nW a.p) a.p.outputs)
    unfold OutputRoute.bound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  exact comp start (carry R (time start))

end Foundations.Yao.AuthRedTransportCost
