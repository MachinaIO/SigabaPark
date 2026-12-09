import Definitions.Def_Foundations_Impl_DDHOT_AlgorithmIO

/-! # Honest-input execution of the bit OT s1 program -/
namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing
open DHM SchnorrM SchnorrM.SchnorrImpl ElGamalM ElGamalM.ElG NumberKit
set_option linter.unusedSimpArgs false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

theorem run_s1 (P : DLog.ZpParams) (hv : P.Valid) (k t : ℕ) (i j : Bool) (s : List Bool)
    (hr : s.length = 2*t) : (s1M P k t).run
      (encodeTuple [OT.paramsWord (params k t),[i],[j],s]) = PMF.pure (encodeTuple [elt P (scalar P (s.take t))]) := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  let ws := [OT.paramsWord (params k t),[i],[j],s]
  let x := encodeTuple ws
  let s0 := run (setupC P) (Function.update (inputStore 0 x) 2 [])
  have ini : Init P s0 x [] := init_setupC P x []
  have hx : x.length ≤ cap P k t := by simp [x, ws,cap,pw_len,request,response,GGM.length_encodeTuple',elt,ElG.length_elt,encBit,hr]; omega
  have hb : ∀ w ∈ ws, w.length < cap P k t := by
    intro w hw
    simp only [ws,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [cap,pw_len,request,response,GGM.length_encodeTuple',elt,ElG.length_elt,encBit,hr] <;> omega
  change (s1M P k t).run x = _
  rw [s1M, run_machB_zero (s1Shape P k t) _ x (by omega)]
  simp only [s1Setup,run_seq]
  let a0 := parsed s0 0 [10,11,12,13] ws
  have h0 : run (GlueP.rdL 0 18 (cap P k t) [10,11,12,13]) s0 = a0 :=
    read_frames s0 0 [10,11,12,13] ws _ ini.t0 (ini.blank 18 (by decide)) (by decide) rfl
      (by decide) (by decide) hb
  rw [h0]
  let pre0 := Function.update (Function.update a0 (14:Fin 42) (s.take t)) (13:Fin 42) (s.drop t)
  have ee0 : run (GlueP.mvL 14 13 t) a0 = pre0 := by
    rw [GlueP.run_mvL (by decide)]; simp (disch := decide) [a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,pre0]
  rw [ee0]
  have clean : Blank19 pre0 := by
    simp only [pre0,a0,parsed,GlueP.updApp,ws]
    repeat apply Blank19.update _ (by decide)
    exact ini.blank19
  simp only [s1Core,run_seq]
  let ar0 := Function.update pre0 (15:Fin 42) (wide P (scalar P (s.take t)))
  have op0 : run (map s1Map0 ModArith.powModP) pre0 = ar0 := by
    have step := pow_reg P hv s1Map0 (by decide) (by decide) pre0 clean
      0 1 (s.take t)
      (by change pre0 4 = _; simp (disch := decide) [pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre0 6 = _; simp (disch := decide) [pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre0 14 = _; simp (disch := decide) [pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre0 5 = _; simp (disch := decide) [pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
    rw [step]
    simp [ar0,show s1Map0 0 = 15 from rfl,scalar_val,mask,bitExp,mul_comm,add_comm]
  rw [op0]
  rw [s1Post,run_packFrames (by decide) _ _ (by simp (disch := decide) [ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit])]
  · simp (disch := decide) [ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,low,encodeTuple_cons,encodeTuple_nil]
  · intro a ha; simp only [List.mem_singleton] at ha; subst a
    simp (disch := decide) [ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,wide,DHImpl.W]

end Foundations.DDHOT.Tape
