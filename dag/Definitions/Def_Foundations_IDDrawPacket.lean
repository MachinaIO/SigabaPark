import Definitions.Def_Foundations_IDHostSetup
/-! # Execution and uniform cost of the randomized replay scheduler -/
namespace Foundations.IDHostRandom
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM MerkleBounds IDHostCircuit GGMHM GlueP
open IDNamedFork (C)
attribute [local irreducible] repack IDHostExtract.machine IDHostDraw.stage
theorem repacked (i : Arg) (x b p y : W) (v u : Fin i.r → C i.h)
    (cap : (encodeTuple [x,p,y]).length ≤ i.L) (hb : b.length=i.A.time) :
    let bx := (Cascade.PacketRoute.field_len _ x (by simp : x∈[x,p,y])).trans cap
    let s := sample i x b v u (srcFits i b x hb bx)
    (repack.gate i).M.run (drawn i x b p y v u)=PMF.pure (IDHostExtract.packet (cfg i) s p y) := by
  have bx := (Cascade.PacketRoute.field_len _ x (by simp : x∈[x,p,y])).trans cap
  let s := sample i x b v u (srcFits i b x hb bx)
  let w := drawn i x b p y v u
  have bound : w.length≤limit i := by
    have four (a b c d : W) : (encodeTuple [a,b,c,d]).length=2*(a.length+b.length+c.length+d.length)+4 := by simp [GGM.length_encodeTuple'];omega
    simp only [w,drawn,four,hb,IDForkBankWires.width,List.length_ofFn,limit];omega
  let ww : inp.D i := ⟨w,bound⟩
  have value : repack.value i ww=IDHostExtract.packet (cfg i) s p y := by
    rw [fields]
    let bank := fun f : Fin i.r → C i.h => IDChallengeBankTape.answers (List.ofFn f)
    change encodeTuple [encodeTuple [encodeTuple [nth 0 w,nth 0 (nth 3 w)],nth 1 w,nth 2 w],encodeTuple [nth 1 (nth 3 w),nth 2 (nth 3 w)]]=encodeTuple [encodeTuple [IDPairLoader.outer b x,bank v,bank u],encodeTuple [p,y]]
    simp only [w,drawn,nth_tuple,List.getD_cons_zero,List.getD_cons_succ,bank]
    simp only [IDPairLoader.outer,encodeTuple_cons,encodeTuple_nil,List.append_nil]
  have enc : (repack.gate i).M.run w=PMF.pure (IDHostExtract.packet (cfg i) s p y) :=
    Eq.trans (repack.run i ww) (congrArg PMF.pure value)
  exact enc
theorem packet_fits (i : Arg) (x b p y : W) (v u : Fin i.r → C i.h)
    (cap : (encodeTuple [x,p,y]).length ≤ i.L) (hb : b.length=i.A.time) :
    let bx := (Cascade.PacketRoute.field_len _ x (by simp : x∈[x,p,y])).trans cap
    let s := sample i x b v u (srcFits i b x hb bx)
    (IDHostExtract.packet (cfg i) s p y).length ≤ (cfg i).cap := by
  have bx := (Cascade.PacketRoute.field_len _ x (by simp : x∈[x,p,y])).trans cap
  let s := sample i x b v u (srcFits i b x hb bx)
  have hs := IDHostSchedule.input.fits (cfg i).pass s
  have ha : (encodeTuple [p,y]).length ≤ i.L := by simp [GGM.length_encodeTuple'] at cap ⊢;omega
  have two (a b : W) : (encodeTuple [a,b]).length=2*a.length+2*b.length+2 := by simp [GGM.length_encodeTuple'];omega
  have fits : (IDHostExtract.packet (cfg i) s p y).length ≤ (cfg i).cap := by
    rw [IDHostExtract.packet,two];change _≤2*(IDHostSchedule.input.cap (cfg i).pass)+2*i.L+2;omega
  exact fits
end Foundations.IDHostRandom
