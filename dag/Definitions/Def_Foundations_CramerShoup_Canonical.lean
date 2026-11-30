import Definitions.Def_Foundations_CramerShoup_Pipeline

/-! # Canonical residues of ciphertext group fields

The first field may contain any representation. Reduction modulo the public
modulus and a fixed-width output give a canonical candidate. Matching the
reconstructed ciphertext against the original enforces both width and range.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM SchnorrImpl ElGamalM

variable (C : CramerShoup.Comp)

def canon (v : List Bool) := toBits C.P.width (val v % C.P.p)

def canonSetup : Prog 42 := setupC C.P ⨾ rdN 12 0 18 (Nb C)
def uCanon : Fin 20 → Fin 42 := ![13,4,12,5,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]
def canonCore : Prog 42 := map uCanon ModArith.mulModP
def canonPost : Prog 42 := outG 1 13 C.P.width ⨾ NumberKit.moveN 1 0 (nn C)

theorem canonShape : ShapeX 0 (canonSetup C) canonCore (canonPost C)
    (1+pcount (canonSetup C)) (pcount (canonPost C)) where
  lf_setup := ⟨lf_setupC _, lf_rdN _ _ _ _⟩
  cf_setup := cf_seq (cf_setupC _) (cf_rdN _ _ _ _)
  wf_setup := wf_of_lf _ ⟨lf_setupC _,lf_rdN _ _ _ _⟩
  ng_core := rfl
  wf_core := WF.map (show Function.Injective uCanon by decide) ModArith.wf_mulModP
  tbC_core := by simp only [canonCore,Prog.tbC_map,ModArith.tbC_mulModP]; decide
  tbD_core := by simp only [canonCore,Prog.tbD_map,ModArith.tbD_mulModP]; decide
  lf_post := ⟨lf_outG _ _ _,ElG.lf_moveN _ _ _⟩
  cf_post := cf_seq (cf_outG _ _ _) (NumberKit.coinFree_moveN _ _ _)
  wf_post := ⟨wf_outG _ _ _,NumberKit.wf_moveN _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def canonM := machB 0 (canonSetup C) canonCore (canonPost C) (nn C)

theorem bounded_canon : Bounded (fun C _ => canonM C) := by
  refine ⟨KMX,4,fun C t => ?_⟩
  have hn := nn_le C t
  have hN := Nb_le C t
  have hw : C.P.width ≤ X C t := by unfold X; omega
  have h1 := one_le_X C t
  apply machCostX (canonShape C)
  · simp only [canonCore,Prog.size_map,(ModArith.bounds_mulModP 0).2.2]; decide
  · exact h1
  · simp only [canonSetup,pcount,pcount_setupC,pcount_rdN]; omega
  · simp only [canonPost,pcount,pcount_outG,ElG.pcount_moveN]; omega
  · omega

theorem deterministic_canon : (canonM C).Deterministic := deterministic_machBX (canonShape C) _

theorem run_canonM (hv : C.P.Valid) (v : List Bool) (save : List (List Bool))
    (hl : v.length < Nb C) (hx : (encodeTuple (v::save)).length ≤ nn C) :
    (canonM C).run (encodeTuple (v::save)) = PMF.pure (encodeTuple (canon C v::save)) := by
  rw [canonM,run_machBX_zero_of_le (canonShape C) _ _ hx,canonSetup,run_seq]
  let s := run (setupC C.P) (Function.update (inputStore 0 (encodeTuple (v::save))) 2 [])
  have hi : Init C.P s (encodeTuple (v::save)) [] := init_setupC _ _ _
  change PMF.pure (run _ (run _ (run _ s)) 1) = _
  rw [run_rdN (o := 12) (by decide) (by decide) (by decide) v (encodeTuple save) _ s
    (by rw [hi.t0,Prog.encodeTuple_cons]) (hi.blank _ (by decide)) hl,
    hi.blank 12 (by decide),List.nil_append]
  let u := Function.update (Function.update s (12 : Fin 42) v) 0 (encodeTuple save)
  have hb : Blank19 u := (hi.blank19.update (by decide) _).update (by decide) _
  have hc : Consts C.P u := (hi.consts.update (by decide) _).update (by decide) _
  change PMF.pure (run _ (run canonCore u) 1) = _
  rw [canonCore,ModArith.run_map_mulModP (u := uCanon) (by decide) u
    (fun j hj => hb _ ((show ∀ j : Fin 20, 4 ≤ j.val → 19 ≤ (uCanon j).val by decide) _ hj))
    (by change (u 4).length = (u 5).length; simp [hc.h4,hc.h5])
    (by change u 5 ≠ []; rw [hc.h5]; exact DHImpl.ne_nil_W DHImpl.len_Mw)
    (by change val (u 4) < val (u 5); rw [hc.h4,hc.h5,DHImpl.val_ONEw hv,DHImpl.val_Mw hv]; exact hv.1.one_lt)
    (by change 2*val (u 5) ≤ 2^(u 5).length; rw [hc.h5,DHImpl.val_Mw hv,DHImpl.len_Mw]; exact DHImpl.two_p_le hv)]
  change PMF.pure (run _ (Function.update u 13 (ModArith.mulModW (u 5) (u 4) (u 12))) 1) = _
  have h12 : u 12 = v := by simp [u]
  rw [ModArith.mulModW,hc.h5,hc.h4,h12,DHImpl.val_ONEw hv,DHImpl.val_Mw hv,DHImpl.len_Mw,one_mul,
    canonPost,run_seq,run_outG (by decide) _ _ (by simp [DHImpl.W]), NumberKit.run_moveN (by decide)]
  have hl' : (encodeTuple save).length ≤ nn C := by rw [Prog.encodeTuple_cons,List.length_append] at hx; omega
  simp [u,hi.t1,DHImpl.take_W,canon,List.take_of_length_le hl',Prog.encodeTuple_cons]

theorem canon_length (v : List Bool) : (canon C v).length = C.P.width := length_toBits _ _

theorem canon_val (hv : C.P.Valid) (v : List Bool) : val (canon C v) = val v % C.P.p :=
  ModArith.toBits_lt_val (lt_trans (Nat.mod_lt _ (p_pos hv)) (DHImpl.valid_facts hv).2.2.2)

theorem canon_eq_of_inG (hv : C.P.Valid) {v : List Bool} (hg : CramerShoup.InG C v) : canon C v = v := by
  obtain ⟨hl,hv',_⟩ := (inG_iff hv v).mp hg
  rw [canon,Nat.mod_eq_of_lt hv',← hl,toBits_val]

end Foundations.CSM
