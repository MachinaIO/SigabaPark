import Definitions.Def_Foundations_Impl_DDHOT_WrapperTape

/-! # Correctness of the DDH OT wrapper on every encoded challenge triple -/

namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DHM SchnorrM SchnorrM.SchnorrImpl ElGamalM ElGamalM.ElG NumberKit
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

theorem wrapper_post (P : DLog.ZpParams) (t : ℕ) (σ : Bool) (s : Store 42)
    (δ β a b : ZMod P.q) (r : List Bool) (hr : r.length = t)
    (h1 : s 1 = []) (h2 : s 2 = r) (h10 : s 10 = wide P δ) (h11 : s 11 = wide P β)
    (h15 : s 15 = wide P a) (h17 : s 17 = wide P b) (h30 : s 30 = []) :
    run (wrapperPost P t σ) s 1 =
      encodeTuple [encBit σ,r,elt P δ,
        response P β (if σ then b else a) (if σ then a else b)] := by
  let l : Fin 42 := if σ then 17 else 15
  let u : Fin 42 := if σ then 15 else 17
  let a' := if σ then b else a
  let b' := if σ then a else b
  have hl : s l = wide P a' := by cases σ <;> assumption
  have hu : s u = wide P b' := by cases σ <;> assumption
  have hlu : u ≠ l := by cases σ <;> decide
  have hA (i : Fin 42) (hi : i ∈ [1,2,10,11,30]) : i ≠ l ∧ i ≠ u := by
    cases σ <;> simp [l,u] at * <;> rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
  have l30 : l ≠ 30 := (hA 30 (by simp)).1.symm
  have u30 : u ≠ 30 := (hA 30 (by simp)).2.symm
  simp only [wrapperPost,run_seq]
  have in0 : s 11 = wide P β := by simp [Function.update_apply, h1,h2,h10,h11,h30,hl,hu,hlu, l30,u30,Ne.symm l30,Ne.symm u30,Ne.symm (hA 11 (by simp)).1,Ne.symm (hA 11 (by simp)).2, (hA 1 (by simp)).1,(hA 1 (by simp)).2,(hA 2 (by simp)).1,(hA 2 (by simp)).2,(hA 10 (by simp)).1,(hA 10 (by simp)).2,(hA 11 (by simp)).1,(hA 11 (by simp)).2,(hA 30 (by simp)).1,(hA 30 (by simp)).2, response,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have len0 : (wide P β).length ≥ P.width := by simp [wide,DHImpl.W,hr]
  let v0 := Function.update (Function.update s (30 : Fin 42) (s 30 ++ MultiTapeTM.frame (elt P β))) (11 : Fin 42) ((wide P β).drop (P.width))
  have e0 : run (outG 30 11 (P.width)) s = v0 := by
    rw [run_outG (by decide) _ _ (by rw [in0]; omega)]
    simp [in0, v0, low, ← hr]
  rw [e0]
  have in1 : v0 l = wide P a' := by simp [Function.update_apply, v0, h1,h2,h10,h11,h30,hl,hu,hlu, l30,u30,Ne.symm l30,Ne.symm u30,Ne.symm (hA 11 (by simp)).1,Ne.symm (hA 11 (by simp)).2, (hA 1 (by simp)).1,(hA 1 (by simp)).2,(hA 2 (by simp)).1,(hA 2 (by simp)).2,(hA 10 (by simp)).1,(hA 10 (by simp)).2,(hA 11 (by simp)).1,(hA 11 (by simp)).2,(hA 30 (by simp)).1,(hA 30 (by simp)).2, response,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have len1 : (wide P a').length ≥ P.width := by simp [wide,DHImpl.W,hr]
  let v1 := Function.update (Function.update v0 (30 : Fin 42) (v0 30 ++ MultiTapeTM.frame (elt P a'))) (l : Fin 42) ((wide P a').drop (P.width))
  have e1 : run (outG 30 l (P.width)) v0 = v1 := by
    rw [run_outG l30 _ _ (by rw [in1]; omega)]
    simp [in1, v1, low, ← hr]
  rw [e1]
  have in2 : v1 u = wide P b' := by simp [Function.update_apply, v0,v1, h1,h2,h10,h11,h30,hl,hu,hlu, l30,u30,Ne.symm l30,Ne.symm u30,Ne.symm (hA 11 (by simp)).1,Ne.symm (hA 11 (by simp)).2, (hA 1 (by simp)).1,(hA 1 (by simp)).2,(hA 2 (by simp)).1,(hA 2 (by simp)).2,(hA 10 (by simp)).1,(hA 10 (by simp)).2,(hA 11 (by simp)).1,(hA 11 (by simp)).2,(hA 30 (by simp)).1,(hA 30 (by simp)).2, response,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have len2 : (wide P b').length ≥ P.width := by simp [wide,DHImpl.W,hr]
  let v2 := Function.update (Function.update v1 (30 : Fin 42) (v1 30 ++ MultiTapeTM.frame (elt P b'))) (u : Fin 42) ((wide P b').drop (P.width))
  have e2 : run (outG 30 u (P.width)) v1 = v2 := by
    rw [run_outG u30 _ _ (by rw [in2]; omega)]
    simp [in2, v2, low, ← hr]
  rw [e2]
  let v3 := Function.update v2 (1 : Fin 42) (MultiTapeTM.frame [σ])
  have e3 : run (emitW 1 (MultiTapeTM.frame [σ])) v2 = v3 := by
    rw [run_emitW]; simp [Function.update_apply, v0,v1,v2, h1,h2,h10,h11,h30,hl,hu,hlu, l30,u30,Ne.symm l30,Ne.symm u30,Ne.symm (hA 11 (by simp)).1,Ne.symm (hA 11 (by simp)).2, (hA 1 (by simp)).1,(hA 1 (by simp)).2,(hA 2 (by simp)).1,(hA 2 (by simp)).2,(hA 10 (by simp)).1,(hA 10 (by simp)).2,(hA 11 (by simp)).1,(hA 11 (by simp)).2,(hA 30 (by simp)).1,(hA 30 (by simp)).2, response,encodeTuple_cons,encodeTuple_nil,List.append_assoc,v3]
  rw [e3]
  have in4 : v3 2 = r := by simp [Function.update_apply, v0,v1,v2,v3, h1,h2,h10,h11,h30,hl,hu,hlu, l30,u30,Ne.symm l30,Ne.symm u30,Ne.symm (hA 11 (by simp)).1,Ne.symm (hA 11 (by simp)).2, (hA 1 (by simp)).1,(hA 1 (by simp)).2,(hA 2 (by simp)).1,(hA 2 (by simp)).2,(hA 10 (by simp)).1,(hA 10 (by simp)).2,(hA 11 (by simp)).1,(hA 11 (by simp)).2,(hA 30 (by simp)).1,(hA 30 (by simp)).2, response,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have len4 : (r).length ≥ t := by simp [wide,DHImpl.W,hr]
  let v4 := Function.update (Function.update v3 (1 : Fin 42) (v3 1 ++ MultiTapeTM.frame (r))) (2 : Fin 42) ((r).drop (t))
  have e4 : run (outG 1 2 (t)) v3 = v4 := by
    rw [run_outG (by decide) _ _ (by rw [in4]; omega)]
    simp [in4, v4, low, ← hr]
  rw [e4]
  have in5 : v4 10 = wide P δ := by simp [Function.update_apply, v0,v1,v2,v3,v4, h1,h2,h10,h11,h30,hl,hu,hlu, l30,u30,Ne.symm l30,Ne.symm u30,Ne.symm (hA 11 (by simp)).1,Ne.symm (hA 11 (by simp)).2, (hA 1 (by simp)).1,(hA 1 (by simp)).2,(hA 2 (by simp)).1,(hA 2 (by simp)).2,(hA 10 (by simp)).1,(hA 10 (by simp)).2,(hA 11 (by simp)).1,(hA 11 (by simp)).2,(hA 30 (by simp)).1,(hA 30 (by simp)).2, response,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have len5 : (wide P δ).length ≥ P.width := by simp [wide,DHImpl.W,hr]
  let v5 := Function.update (Function.update v4 (1 : Fin 42) (v4 1 ++ MultiTapeTM.frame (elt P δ))) (10 : Fin 42) ((wide P δ).drop (P.width))
  have e5 : run (outG 1 10 (P.width)) v4 = v5 := by
    rw [run_outG (by decide) _ _ (by rw [in5]; omega)]
    simp [in5, v5, low, ← hr]
  rw [e5]
  have in6 : v5 30 = response P β a' b' := by simp [Function.update_apply, v0,v1,v2,v3,v4,v5, h1,h2,h10,h11,h30,hl,hu,hlu, l30,u30,Ne.symm l30,Ne.symm u30,Ne.symm (hA 11 (by simp)).1,Ne.symm (hA 11 (by simp)).2, (hA 1 (by simp)).1,(hA 1 (by simp)).2,(hA 2 (by simp)).1,(hA 2 (by simp)).2,(hA 10 (by simp)).1,(hA 10 (by simp)).2,(hA 11 (by simp)).1,(hA 11 (by simp)).2,(hA 30 (by simp)).1,(hA 30 (by simp)).2, response,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have len6 : (response P β a' b').length = 6*P.width+3 := by simp [response,encodeTuple_cons,encodeTuple_nil,Prog.length_frame,elt,ElG.length_elt]; omega
  let v6 := Function.update (Function.update v5 (1 : Fin 42) (v5 1 ++ MultiTapeTM.frame (response P β a' b'))) (30 : Fin 42) ((response P β a' b').drop (6*P.width+3))
  have e6 : run (outG 1 30 (6*P.width+3)) v5 = v6 := by
    rw [run_outG (by decide) _ _ (by rw [in6]; omega)]
    simp [in6, v6, low, ← hr, ← len6]
  rw [e6]
  simp [Function.update_apply, v0,v1,v2,v3,v4,v5, h1,h2,h10,h11,h30,hl,hu,hlu, l30,u30,Ne.symm l30,Ne.symm u30,Ne.symm (hA 11 (by simp)).1,Ne.symm (hA 11 (by simp)).2, (hA 1 (by simp)).1,(hA 1 (by simp)).2,(hA 2 (by simp)).1,(hA 2 (by simp)).2,(hA 10 (by simp)).1,(hA 10 (by simp)).2,(hA 11 (by simp)).1,(hA 11 (by simp)).2,(hA 30 (by simp)).1,(hA 30 (by simp)).2, response,encodeTuple_cons,encodeTuple_nil,List.append_assoc,v6,encBit,a',b']

theorem wrapper_word (P : DLog.ZpParams) (hv : P.Valid) (t : ℕ) (σ i j : Bool)
    (δ β z : ℕ) (r : List Bool) (hr : r.length = t) :
    run (wrapperPost P t σ) (run wrapperCore (run (wrapperSetup P σ i j)
      (Function.update (inputStore 0 (P.elt δ ++ P.elt β ++ P.elt z)) 2 r))) 1 =
      encodeTuple [encBit σ,r,elt P δ,hybridReply P σ i j (scalar P r) β z] := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  let x := P.elt δ ++ P.elt β ++ P.elt z
  let s := run (setupC P) (Function.update (inputStore 0 x) 2 r)
  have hi : Init P s x r := init_setupC P x r
  let t1 := Function.update (Function.update s 0 (P.elt β ++ P.elt z)) (10:Fin 42) (wide P δ)
  let t2 := Function.update (Function.update t1 0 (P.elt z)) (11:Fin 42) (wide P β)
  let t3 := Function.update (Function.update t2 0 []) (12:Fin 42) (wide P z)
  let sel := bitExp P (if σ then j else i)
  let both := bitExp P i + bitExp P j
  let pre := Function.update (Function.update t3 13 (wide P sel)) (14:Fin 42) (wide P both)
  have epre : run (wrapperSetup P σ i j) (Function.update (inputStore 0 x) 2 r) = pre := by
    simp only [wrapperSetup,run_seq]
    change run _ (run _ (run _ (run _ (run _ s)))) = _
    rw [run_grab P hv 10 (by decide) s δ (P.elt β ++ P.elt z)
      (by simp [hi.t0,x,List.append_assoc]) (hi.blank _ (by decide))]
    change run _ (run _ (run _ (run _ t1))) = _
    rw [run_grab P hv 11 (by decide) t1 β (P.elt z) (by simp [t1]) (by simp [t1,hi.blank 11 (by decide)])]
    change run _ (run _ (run _ t2)) = _
    rw [run_grab P hv 12 (by decide) t2 z [] (by simp [t2]) (by simp [t2,t1,hi.blank 12 (by decide)])]
    change run _ (run _ t3) = _
    simp [pre,sel,both,run_emitW,t3,t2,t1,hi.blank 13 (by decide),hi.blank 14 (by decide)]
  have hB : Blank19 pre :=
    (((((((hi.blank19.update (by decide) _).update (by decide) _).update (by decide) _).update
      (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _).update (by decide) _
  let selC := sel + (β:ZMod P.q) * val r
  let aux := both + (z:ZMod P.q)
  let other := aux - selC
  let st1 := Function.update pre (15:Fin 42) (wide P selC)
  let st2 := Function.update st1 (16:Fin 42) (wide P aux)
  let st3 := Function.update st2 (17:Fin 42) (wide P other)
  have e0 : run (map wMap0 ModArith.powModP) pre = st1 := by
    have step := pow_reg P hv wMap0 (by decide) (by decide) pre hB
      sel (β : ZMod P.q) r
      (by change pre 13 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
      (by change pre 11 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
      (by change pre 2 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
      (by change pre 5 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
    rw [step]
    rfl
  have e1 : run (map wMap1 ModArith.powModP) st1 = st2 := by
    have step := pow_reg P hv wMap1 (by decide) (by decide) st1 (hB.update (by decide) _)
      both (z : ZMod P.q) (DHImpl.ONEw P)
      (by change st1 14 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
      (by change st1 12 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
      (by change st1 4 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
      (by change st1 5 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
    rw [step]
    simp [st2,aux,DHImpl.val_ONEw hv,show wMap1 0 = 16 from rfl]
  have e2 : run (map wMap2 ModArith.powModP) st2 = st3 := by
    have step := pow_reg P hv wMap2 (by decide) (by decide) st2 ((hB.update (by decide) _).update (by decide) _)
      aux selC (QM1w P)
      (by change st2 16 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
      (by change st2 15 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
      (by change st2 7 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
      (by change st2 5 = _; simp [pre,st1,st2,t1,t2,t3,hi.consts.h4,hi.consts.h5,hi.consts.h7,hi.t2])
    rw [step]
    have hq : ((P.q - 1 : ℕ) : ZMod P.q) = -1 := by
      rw [Nat.cast_sub hv.2.1.one_le, ZMod.natCast_self]; simp
    simp [st3,other,sub_eq_add_neg,val_QM1w hv,hq,show wMap2 0 = 17 from rfl]

  change run _ (run wrapperCore (run (wrapperSetup P σ i j) (Function.update (inputStore 0 x) 2 r))) 1 = _
  rw [epre,wrapperCore,run_seq,run_seq,e0,e1,e2]
  rw [wrapper_post P t σ st3 δ β selC other r hr]
  all_goals try (solve | simp [st3,st2,st1,pre,t3,t2,t1,hi.t1,hi.t2,hi.blank 30 (by decide)])
  cases σ <;> simp [hybridReply,mask,selC,other,aux,sel,both,bitExp,scalar_val,sub_eq_add_neg] <;>
    congr 2 <;> ring

noncomputable def wrapper (P : DLog.ZpParams) (t : ℕ) (σ i j : Bool) (A : Machine) :=
  (wrapperPrep P t σ i j).andThenLin A

theorem wrapper_law (P : DLog.ZpParams) (hv : P.Valid) (t : ℕ) (σ i j : Bool) (A : Machine) :
    WrapperLaw P t σ i j A (wrapper P t σ i j A) := by
  intro δ β z
  rw [wrapper, Machine.run_andThenLin, wrapperPrep,run_machB (wrapperShape P t σ i j),
    List.take_of_length_le (by simp [ElG.length_elt]; omega),PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  simp only [Function.comp_apply]
  rw [wrapper_word P hv t σ i j δ β z r (BitString.length_of_mem_support_uniformList hr)]
end Foundations.DDHOT.Tape
