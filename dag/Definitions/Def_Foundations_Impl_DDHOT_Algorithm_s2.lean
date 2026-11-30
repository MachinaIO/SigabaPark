import Definitions.Def_Foundations_Impl_DDHOT_AlgorithmIO

/-! # Honest-input execution of the bit OT s2 program -/
namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing
open DHM SchnorrM SchnorrM.SchnorrImpl ElGamalM ElGamalM.ElG NumberKit
set_option linter.unusedSimpArgs false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

theorem run_s2 (P : DLog.ZpParams) (hv : P.Valid) (k t : ℕ) (i j : Bool) (s : List Bool) (u : ZMod P.q × ZMod P.q)
    (hr : s.length = 2*t) : (s2M P k t).run
      (encodeTuple [OT.paramsWord (params k t),[i],[j],s,request P u]) = PMF.pure (encodeTuple [response P (scalar P (s.drop t)) (mask P u.1 (scalar P (s.drop t)) i) (mask P u.2 (scalar P (s.drop t)) j)]) := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  let ws := [OT.paramsWord (params k t),[i],[j],s,request P u]
  let x := encodeTuple ws
  let s0 := run (setupC P) (Function.update (inputStore 0 x) 2 [])
  have ini : Init P s0 x [] := init_setupC P x []
  have hx : x.length ≤ cap P k t := by simp [x, ws,cap,pw_len,request,response,GGM.length_encodeTuple',elt,ElG.length_elt,encBit,hr]; omega
  have hb : ∀ w ∈ ws, w.length < cap P k t := by
    intro w hw
    simp only [ws,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> simp [cap,pw_len,request,response,GGM.length_encodeTuple',elt,ElG.length_elt,encBit,hr] <;> omega
  change (s2M P k t).run x = _
  rw [s2M, run_machB_zero (s2Shape P k t) _ x (by omega)]
  simp only [s2Setup,run_seq]
  let a0 := parsed s0 0 [10,11,12,13,14] ws
  have h0 : run (GlueP.rdL 0 18 (cap P k t) [10,11,12,13,14]) s0 = a0 :=
    read_frames s0 0 [10,11,12,13,14] ws _ ini.t0 (ini.blank 18 (by decide)) (by decide) rfl
      (by decide) (by decide) hb
  rw [h0]
  let a1 := parsed a0 14 [15,16] [elt P u.1,elt P u.2]
  have h1 : run (GlueP.rdL 14 18 (cap P k t) [15,16]) a0 = a1 := by
    apply read_frames
    · simp (disch := decide) [a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,request,response]
    · simp (disch := decide) [a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit]
    · decide
    · rfl
    · decide
    · decide
    · intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;> simp [elt,ElG.length_elt,cap] <;> omega
  rw [h1]
  let pre0 := Function.update a1 (15:Fin 42) (wide P u.1)
  have ee0 : run (.prim (.snoc 15 false)) a1 = pre0 := by
    simp (disch := decide) [a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,pre0,run_prim,Prim.apply]
  rw [ee0]
  let pre1 := Function.update pre0 (16:Fin 42) (wide P u.2)
  have ee1 : run (.prim (.snoc 16 false)) pre0 = pre1 := by
    simp (disch := decide) [pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,pre1,run_prim,Prim.apply]
  rw [ee1]
  let pre2 := Function.update pre1 (13:Fin 42) (s.drop t)
  have ee2 : run (GlueP.dropL 13 t) pre1 = pre2 := by
    rw [GlueP.run_dropL]; simp (disch := decide) [pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,pre2]
  rw [ee2]
  let pre3 := Function.update pre2 (10:Fin 42) (wide P (bitExp P i))
  have ee3 : run (bitBase 11 10) pre2 = pre3 := by
    apply choose_reg P hv <;> simp (disch := decide) [pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit]
  rw [ee3]
  let pre4 := Function.update pre3 (14:Fin 42) (wide P (bitExp P j))
  have ee4 : run (bitBase 12 14) pre3 = pre4 := by
    apply choose_reg P hv <;> simp (disch := decide) [pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit]
  rw [ee4]
  have clean : Blank19 pre4 := by
    simp only [pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws]
    repeat apply Blank19.update _ (by decide)
    exact ini.blank19
  simp only [s2Core,run_seq]
  let ar0 := Function.update pre4 (17:Fin 42) (wide P (scalar P (s.drop t)))
  have op0 : run (map s2Map0 ModArith.powModP) pre4 = ar0 := by
    have step := pow_reg P hv s2Map0 (by decide) (by decide) pre4 clean
      0 1 (s.drop t)
      (by change pre4 4 = _; simp (disch := decide) [pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre4 6 = _; simp (disch := decide) [pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre4 13 = _; simp (disch := decide) [pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre4 5 = _; simp (disch := decide) [pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
    rw [step]
    simp [ar0,show s2Map0 0 = 17 from rfl,scalar_val,mask,bitExp,mul_comm,add_comm]
  rw [op0]
  let ar1 := Function.update ar0 (7:Fin 42) (wide P (mask P u.1 (scalar P (s.drop t)) i))
  have op1 : run (map s2Map1 ModArith.powModP) ar0 = ar1 := by
    have step := pow_reg P hv s2Map1 (by decide) (by decide) ar0 (clean.update (by decide) _)
      (bitExp P i) u.1 (s.drop t)
      (by change ar0 10 = _; simp (disch := decide) [ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change ar0 15 = _; simp (disch := decide) [ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change ar0 13 = _; simp (disch := decide) [ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change ar0 5 = _; simp (disch := decide) [ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
    rw [step]
    simp [ar1,show s2Map1 0 = 7 from rfl,scalar_val,mask,bitExp,mul_comm,add_comm]
  rw [op1]
  let ar2 := Function.update ar1 (8:Fin 42) (wide P (mask P u.2 (scalar P (s.drop t)) j))
  have op2 : run (map s2Map2 ModArith.powModP) ar1 = ar2 := by
    have step := pow_reg P hv s2Map2 (by decide) (by decide) ar1 ((clean.update (by decide) _).update (by decide) _)
      (bitExp P j) u.2 (s.drop t)
      (by change ar1 14 = _; simp (disch := decide) [ar1,ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change ar1 16 = _; simp (disch := decide) [ar1,ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change ar1 13 = _; simp (disch := decide) [ar1,ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change ar1 5 = _; simp (disch := decide) [ar1,ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
    rw [step]
    simp [ar2,show s2Map2 0 = 8 from rfl,scalar_val,mask,bitExp,mul_comm,add_comm]
  rw [op2]
  unfold s2Post
  rw [run_nested P _ _ (by simp (disch := decide) [ar2,ar1,ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit]) (by simp (disch := decide) [ar2,ar1,ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit]) (by simp (disch := decide) [ar2,ar1,ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit])]
  · simp (disch := decide) [ar2,ar1,ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,low,request,pair,response]
  · intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp (disch := decide) [ar2,ar1,ar0,pre4,pre3,pre2,pre1,pre0,a1,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,wide,DHImpl.W]

end Foundations.DDHOT.Tape
