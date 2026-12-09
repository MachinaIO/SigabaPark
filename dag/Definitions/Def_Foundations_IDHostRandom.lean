import Definitions.Def_Foundations_IDDrawPacket
/-! # Execution and uniform cost of the randomized replay scheduler -/
namespace Foundations.IDHostRandom
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM MerkleBounds IDHostCircuit GGMHM GlueP
open IDNamedFork (C)
attribute [local irreducible] repack IDHostExtract.machine IDHostDraw.stage
theorem consume (i : Arg) (x b p y : W) (v u : Fin i.r → C i.h)
    (cap : (encodeTuple [x,p,y]).length ≤ i.L) (hb : b.length=i.A.time) :
    ((repack.gate i).M.andThenLin (IDHostExtract.machine (cfg i))).run (drawn i x b p y v u)=i.E.run (payload i x b p y v u) := by
  have bx := (Cascade.PacketRoute.field_len _ x (by simp : x∈[x,p,y])).trans cap
  let s := sample i x b v u (srcFits i b x hb bx)
  let pkt := IDHostExtract.packet (cfg i) s p y
  have enc : (repack.gate i).M.run (drawn i x b p y v u)=PMF.pure pkt := repacked i x b p y v u cap hb
  have fits : pkt.length ≤ (cfg i).cap := packet_fits i x b p y v u cap hb
  have followed (M E : Machine) (a b : W) (law : M.run a=PMF.pure b) : (M.andThenLin E).run a=E.run b := by
    rw [Machine.run_andThenLin,law,PMF.pure_bind]
  rw [followed _ _ _ _ enc,IDHostExtract.execution (cfg i) s p y fits]
  apply congrArg i.E.run
  unfold payload
  rw [dif_pos (srcFits i b x hb bx)]
  exact congrArg (fun v => IDHostPost.args i.r (IDHostExtract.saved (cfg i) v p y)) (show s=sample i x b v u (srcFits i b x hb bx) from rfl)
private theorem sampled {B V : Type} (M E : Machine) (x : W) (D : PMF B) (U : PMF V)
    (pack : B → V → V → W) (out : B → V → V → PMF W)
    (law : M.run x=D.bind fun b => U.bind fun v => U.map (pack b v))
    (post : ∀ b∈D.support,∀ v u,E.run (pack b v u)=out b v u) :
    (M.andThenLin E).run x=D.bind fun b => U.bind fun v => U.bind (out b v) := by
  rw [Machine.run_andThenLin,law,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro b hb;rw [PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro v _;rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro u _;exact post b hb v u
theorem execution (i : Arg) (x p y : W) (cap : (encodeTuple [x,p,y]).length ≤ i.L) :
    (machine i).run (encodeTuple [x,p,y])=(uniformWord i.A.time).bind fun b =>
      (Probability.PMF.uniformOfFintype (Fin i.r → C i.h)).bind fun v =>
      (Probability.PMF.uniformOfFintype (Fin i.r → C i.h)).bind fun u => i.E.run (payload i x b p y v u) := by
  exact sampled (draw i).M ((repack.gate i).M.andThenLin (IDHostExtract.machine (cfg i)))
    (encodeTuple [x,p,y]) (uniformWord i.A.time) (Probability.PMF.uniformOfFintype (Fin i.r → C i.h))
    (fun b v u => drawn i x b p y v u) (fun b v u => i.E.run (payload i x b p y v u))
    (IDHostDraw.execution _ _ _ _ _ cap) (fun b hb v u => consume i x b p y v u cap (BitString.length_of_mem_support_uniformList hb))
theorem uniform : ∃ K d : ℕ,∀ i : Arg,(machine i).cost≤K*(size i+1)^d := by
  have a := pt;have b := pr;have c := ph;have d := pl;have ca := pc
  have e : Poly size (fun i => i.E.cost) := linear (by intro i;unfold size;omega)
  have sz : Poly size (fun i => IDHostExtract.size (cfg i)) := by
    simp only [cfg,IDHostExtract.size,IDCompiledCost.size,IDHostSchedule.input]
    repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  obtain ⟨K,d,H⟩ := IDHostExtract.uniform
  have he := ((const K).mul ((sz.add (const 1)).pow d)).of_le (fun i => H (cfg i))
  have hp := repack.cost.of_le (fun i => (repack.gate i).cost)
  have hd := drawCost.of_le (fun i => (draw i).cost)
  have endP := (((const 500000).mul hp).mul he).of_le (fun i => Machine.cost_andThenLin_le_mul (repack.gate i).M (IDHostExtract.machine (cfg i)))
  exact (((const 500000).mul hd).mul endP).of_le (fun i => Machine.cost_andThenLin_le_mul (draw i).M ((repack.gate i).M.andThenLin (IDHostExtract.machine (cfg i))))
end Foundations.IDHostRandom
