import Definitions.Def_Foundations_Impl_DDHOT_AlgorithmIO

/-! # Honest-input execution of the bit OT r1 program -/
namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing
open DHM SchnorrM SchnorrM.SchnorrImpl ElGamalM ElGamalM.ElG NumberKit
set_option linter.unusedSimpArgs false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

theorem run_r1 (P : DLog.ZpParams) (hv : P.Valid) (k t : ℕ) (σ : Bool) (r : List Bool) (δ : ZMod P.q)
    (hr : r.length = t) : (r1M P k t).run
      (encodeTuple [OT.paramsWord (params k t),encBit σ,r,elt P δ]) = PMF.pure (encodeTuple [request P (pair P σ δ (scalar P r))]) := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  let ws := [OT.paramsWord (params k t),encBit σ,r,elt P δ]
  let x := encodeTuple ws
  let s0 := run (setupC P) (Function.update (inputStore 0 x) 2 [])
  have ini : Init P s0 x [] := init_setupC P x []
  have hx : x.length ≤ cap P k t := by simp [x, ws,cap,pw_len,request,response,GGM.length_encodeTuple',elt,ElG.length_elt,encBit,hr]; omega
  have hb : ∀ w ∈ ws, w.length < cap P k t := by
    intro w hw
    simp only [ws,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [cap,pw_len,request,response,GGM.length_encodeTuple',elt,ElG.length_elt,encBit,hr] <;> omega
  change (r1M P k t).run x = _
  rw [r1M, run_machB_zero (r1Shape P k t) _ x (by omega)]
  simp only [r1Setup,run_seq]
  let a0 := parsed s0 0 [10,11,12,13] ws
  have h0 : run (GlueP.rdL 0 18 (cap P k t) [10,11,12,13]) s0 = a0 :=
    read_frames s0 0 [10,11,12,13] ws _ ini.t0 (ini.blank 18 (by decide)) (by decide) rfl
      (by decide) (by decide) hb
  rw [h0]
  let pre0 := Function.update a0 (13:Fin 42) (wide P δ)
  have ee0 : run (.prim (.snoc 13 false)) a0 = pre0 := by
    simp (disch := decide) [a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,pre0,run_prim,Prim.apply]
  rw [ee0]
  have clean : Blank19 pre0 := by
    simp only [pre0,a0,parsed,GlueP.updApp,ws]
    repeat apply Blank19.update _ (by decide)
    exact ini.blank19
  simp only [r1Core,run_seq]
  let ar0 := Function.update pre0 (14:Fin 42) (wide P (scalar P r))
  have op0 : run (map r1Map0 ModArith.powModP) pre0 = ar0 := by
    have step := pow_reg P hv r1Map0 (by decide) (by decide) pre0 clean
      0 1 r
      (by change pre0 4 = _; simp (disch := decide) [pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre0 6 = _; simp (disch := decide) [pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre0 12 = _; simp (disch := decide) [pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change pre0 5 = _; simp (disch := decide) [pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
    rw [step]
    simp [ar0,show r1Map0 0 = 14 from rfl,scalar_val,mask,bitExp,mul_comm,add_comm]
  rw [op0]
  let ar1 := Function.update ar0 (15:Fin 42) (wide P (δ - scalar P r))
  have op1 : run (map r1Map1 ModArith.powModP) ar0 = ar1 := by
    have step := pow_reg P hv r1Map1 (by decide) (by decide) ar0 (clean.update (by decide) _)
      δ (scalar P r) (QM1w P)
      (by change ar0 13 = _; simp (disch := decide) [ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change ar0 14 = _; simp (disch := decide) [ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change ar0 7 = _; simp (disch := decide) [ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
      (by change ar0 5 = _; simp (disch := decide) [ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,one_reg P hv,gen_reg P hv])
    rw [step]
    have hq : ((P.q-1 : ℕ) : ZMod P.q) = -1 := by rw [Nat.cast_sub hv.2.1.one_le,ZMod.natCast_self]; simp
    simp [ar1,show r1Map1 0 = 15 from rfl,scalar_val,mask,bitExp,mul_comm,add_comm,val_QM1w hv,hq,sub_eq_add_neg]
  rw [op1]
  rw [r1Post,run_ifBit]
  have bit : hd (ar1 11) = σ := by simp (disch := decide) [ar1,ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,hd]
  rw [bit]
  cases σ <;> simp only [Bool.false_eq_true,if_false,if_true]
  all_goals
    rw [run_nested P _ _ (by simp (disch := decide) [ar1,ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit]) (by simp (disch := decide) [ar1,ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit]) (by simp (disch := decide) [ar1,ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit])]
    · simp (disch := decide) [ar1,ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,low,request,pair,response]
    · intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl <;> simp (disch := decide) [ar1,ar0,pre0,a0,parsed,GlueP.updApp,ws,ini.t0,ini.t1,ini.t2,ini.blank,ini.consts.h4,ini.consts.h5,ini.consts.h6,ini.consts.h7,pad_elt P hv,encBit,wide,DHImpl.W]

end Foundations.DDHOT.Tape
