import Definitions.Def_Foundations_Impl_DDHOT_AlgorithmIO

/-! # Honest-input execution of the bit OT r2 program -/
namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing
open DHM SchnorrM SchnorrM.SchnorrImpl ElGamalM ElGamalM.ElG NumberKit
set_option linter.unusedSimpArgs false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

theorem run_r2 (P : DLog.ZpParams) (hv : P.Valid) (k t : ℕ) (σ : Bool) (r : List Bool) (δ β c₀ c₁ : ZMod P.q)
    (hr : r.length = t) : (r2M P k t).run
      (encodeTuple [OT.paramsWord (params k t),encBit σ,r,elt P δ,response P β c₀ c₁]) = PMF.pure (encodeTuple [[decide ((if σ then c₁ else c₀) ≠ scalar P r * β)]]) := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  let ws := [OT.paramsWord (params k t),encBit σ,r,elt P δ,response P β c₀ c₁]
  let x := encodeTuple ws
  let s0 := run (setupC P) (Function.update (inputStore 0 x) 2 [])
  have ini : Init P s0 x [] := init_setupC P x []
  have hx : x.length ≤ cap P k t := by simp [x, ws,cap,pw_len,request,response,GGM.length_encodeTuple',elt,ElG.length_elt,encBit,hr]; omega
  have hb : ∀ w ∈ ws, w.length < cap P k t := by
    intro w hw
    simp only [ws,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> simp [cap,pw_len,request,response,GGM.length_encodeTuple',elt,ElG.length_elt,encBit,hr] <;> omega
  change (r2M P k t).run x = _
  rw [r2M, run_machB_zero (r2Shape P k t) _ x (by omega)]
  simp only [r2Setup,run_seq]
  let a0 := parsed s0 0 [10,11,12,13,14] ws
  have h0 : run (GlueP.rdL 0 18 (cap P k t) [10,11,12,13,14]) s0 = a0 :=
    read_frames s0 0 [10,11,12,13,14] ws _ ini.t0 (ini.blank 18 (by decide)) (by decide) rfl
      (by decide) (by decide) hb
  rw [h0]
  let a1 := parsed a0 14 [15,16,17] [elt P β,elt P c₀,elt P c₁]
  have h1 : run (GlueP.rdL 14 18 (cap P k t) [15,16,17]) a0 = a1 := by
    apply read_frames
    · simp (disch := decide) [a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,request,response]
    · simp (disch := decide) [a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit]
    · decide
    · rfl
    · decide
    · decide
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl <;> simp [elt,ElG.length_elt,cap] <;> omega
  rw [h1]
  let pre0 := Function.update a1 (15:Fin 42) (wide P β)
  have ee0 : run (.prim (.snoc 15 false)) a1 = pre0 := by
    simp (disch := decide) [a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,pre0,run_prim,Prim.apply]
  rw [ee0]
  have clean : Blank19 pre0 := by
    simp only [pre0,a1,a0,parsed,GlueP.updApp,ws]
    repeat apply Blank19.update _ (by decide)
    exact ini.blank19
  simp only [r2Core,run_seq]
  let ar0 := Function.update pre0 (18:Fin 42) (wide P (scalar P r * β))
  have op0 : run (map r2Map0 ModArith.powModP) pre0 = ar0 := by
    have step := pow_reg P hv r2Map0 (by decide) (by decide) pre0 clean
      0 β r
      (by change pre0 4 = _; simp (disch := decide) [pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre0 15 = _; simp (disch := decide) [pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre0 12 = _; simp (disch := decide) [pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre0 5 = _; simp (disch := decide) [pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
    rw [step]
    simp [ar0,show r2Map0 0 = 18 from rfl,scalar_val,mask,bitExp,mul_comm,add_comm]
  rw [op0]
  unfold r2Post
  rw [run_receiverOut P hv ar0 σ c₀ c₁ (scalar P r * β)] <;> simp (disch := decide) [ar0,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit]

end Foundations.DDHOT.Tape
