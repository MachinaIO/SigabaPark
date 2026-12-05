import Definitions.Def_Foundations_DLHash_Machines
import Definitions.Def_Foundations_RSATDF_MachFSI_F

/-! # Word evaluation of the RSA compression function
The public word holds the modulus and the public residue.  For L low message bits
the base lies between 2^L and 2^(L+1)-1, so it is positive and below every
admissible modulus of at least 2^(L+1).  B high bits encode the second argument.
The digest has L+3 bits, giving strict compression whenever B>3. -/

namespace Foundations.RSAHashWords
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.DHM Foundations.SchnorrM
open Foundations.SchnorrM.SchnorrImpl NumberKit
open Foundations.DLHashM
open DLHashMach (uG uU uG_inj uU_inj uG_sc uU_sc)

def params (L B sec : ℕ) : CRHash.Params := ⟨sec,{L+B},L+3⟩
def skip (L B sec : ℕ) := (MultiTapeTM.frame (CRHash.paramsWord (params L B sec))).length
def bound (L B sec : ℕ) := skip L B sec + 4*(L+3) + 2*(L+B) + 2
def base (l : List Bool) := val (l ++ [true])
def setup (L B sec e : ℕ) : Prog 42 :=
  dropN 0 (skip L B sec) ⨾ rd 10 (2*(L+3)) [] ⨾ moveN 5 10 (L+3) ⨾
  emitW 5 [false] ⨾ emitW 10 [false] ⨾ rd 11 (L+B) [] ⨾ moveN 6 11 L ⨾
  emitW 6 [true,false,false,false] ⨾ emitW 12 (toBits e.size e) ⨾ emitW 4 (toBits (L+4) 1)

def core : Prog 42 := map uG ModArith.powModP ⨾ map uU ModArith.powModP

def preCost (L B sec e : ℕ) := skip L B sec + 40*(L+B+e.size+1)+80

theorem shape (L B sec e : ℕ) : Shape 0 (setup L B sec e) core (outG 1 16 (L+3))
    (preCost L B sec e) (3*(L+3)+3) where
  lf_setup := ⟨lf_dropN' _,lf_rd _ _ _,lf_moveN _ _ _,lf_emitW _ _,lf_emitW _ _,lf_rd _ _ _,
    lf_moveN _ _ _,lf_emitW _ _,lf_emitW _ _,lf_emitW _ _⟩
  cf_setup := cf_seq (cf_dropN _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_moveN _ _ _)
    (cf_seq (cf_emitW _ _) (cf_seq (cf_emitW _ _) (cf_seq (cf_rd _ _ _) (cf_seq (cf_moveN _ _ _)
      (cf_seq (cf_emitW _ _) (cf_seq (cf_emitW _ _) (cf_emitW _ _)))))))))
  wf_setup := ⟨wf_dropN _ _,wf_rd _ _ _,wf_moveN _ _ _,wf_emitW _ _,wf_emitW _ _,wf_rd _ _ _,
    wf_moveN _ _ _,wf_emitW _ _,wf_emitW _ _,wf_emitW _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uG_inj ModArith.wf_powModP,WF.map uU_inj ModArith.wf_powModP⟩
  tbC_core := by simp only [core,tbC,Prog.tbC_map,ModArith.tbC_powModP]; decide
  tbD_core := by simp only [core,tbD,Prog.tbD_map,ModArith.tbD_powModP]; decide
  lf_post := lf_outG _ _ _
  cf_post := cf_outG _ _ _
  wf_post := wf_outG _ _ _
  pc_pre := by
    simp [setup,pcount,DHM.pcount_dropN,pcount_rd,DLHashMach.pcount_moveN'',pcount_emitW,preCost]
    omega
  pc_post := (pcount_outG _ _ _).le

noncomputable def machine (L B sec e : ℕ) := machB 0 (setup L B sec e) core (outG 1 16 (L+3)) (bound L B sec)

theorem det (L B sec e : ℕ) : (machine L B sec e).Deterministic :=
  deterministic_machB (shape L B sec e) _

theorem cost_uniform : ∃ C : ℕ, ∀ L B sec e, (machine L B sec e).time + (machine L B sec e).descLen ≤
    C*(L+B+sec+e.size+1)^4 := by
  refine ⟨8018*400^4+1038*3^42*80000^2,fun L B sec e => ?_⟩
  let X := L+B+sec+e.size+1
  have hs : skip L B sec = 4*sec+8*(L+B)+4*(L+3)+11 := by
    simp [skip,CRHash.paramsWord,params,encFinset,Prog.length_frame,Prog.encodeTuple_cons,
      Prog.encodeTuple_nil,unary]; omega
  have cs : core.size ≤ 62000 := by simp [core,Prog.size,Prog.size_map,(ModArith.bounds_powModP 0).2.2]
  have h := mach_cost_le (shape L B sec e) cs (bound L B sec) (400*X) (80000*X)
    (by dsimp [bound,preCost,X]; omega) (by dsimp [bound,preCost,X]; omega)
  have h2 : X^2 ≤ X^4 := Nat.pow_le_pow_right (by dsimp [X]; omega) (by decide)
  unfold machine
  refine h.trans ?_
  rw [mul_pow,mul_pow,add_mul]
  dsimp only [X] at *
  nlinarith


private theorem run_powers {u : Fin 28 → Fin 42} (hu : Function.Injective u)
    (hi : ∀ i : Fin 28, 5 ≤ i.val → 19 ≤ (u i).val) (s : Store 42) (hB : Blank19 s)
    {n W : ℕ} (hm : val (s (u 3)) = n) (hl : (s (u 3)).length = W) (hn : 1<n)
    (hw : 2*n ≤ 2^W) (hb : (s (u 1)).length=W) (hc : (s (u 4)).length=W)
    (hv : val (s (u 1))<n) (ha : val (s (u 4))<n) :
    run (map u ModArith.powModP) s = Function.update s (u 0)
      (toBits W (val (s (u 4)) * val (s (u 1))^val (s (u 2)) % n)) := by
  rw [ModArith.run_map_powModP hu s (fun i h => hB _ (hi i h)) (hb.trans hl.symm)
    (hc.trans hl.symm) (fun h => by rw [h] at hm; simp at hm; omega)
    (hm.symm ▸ hv) (hm.symm ▸ ha) (by rw [hm,hl]; exact hw),ModArith.powModW,hl,hm]

private theorem arithmetic (s : Store 42) (hb : Blank19 s) (n W : ℕ) (hn : 1<n)
    (hw : 2*n≤2^W) (hm : val (s 5)=n) (hl : (s 5).length=W)
    (h6 : (s 6).length=W) (h4 : (s 4).length=W) (h10 : (s 10).length=W)
    (h6v : val (s 6)<n) (h10v : val (s 10)<n) (hone : val (s 4)=1) :
    run core s 1 = s 1 ∧ run core s 16 = toBits W
      (val (s 6)^val (s 12) * val (s 10)^val (s 11) % n) := by
  let v := val (s 6)^val (s 12) % n
  let s' := Function.update s 15 (toBits W v)
  have h₁ : run (map uG ModArith.powModP) s = s' := by
    rw [run_powers uG_inj uG_sc s hb hm hl hn hw h6 h4 h6v (hone.symm ▸ hn)]
    change Function.update s 15 (toBits W (val (s 4)*_ % n)) = _
    rw [hone,one_mul]
    rfl
  have hv : v<n := Nat.mod_lt _ (by omega)
  have h15 : val (s' 15)=v := by simp [s',ModArith.toBits_lt_val (show v<2^W by omega)]
  have h₂ := run_powers uU_inj uU_sc s' (hb.update (by decide) _) (n:=n) (W:=W)
    (by change val (s' 5)=n; simpa [s'] using hm)
    (by change (s' 5).length=W; simpa [s'] using hl) hn hw
    (by change (s' 10).length=W; simpa [s'] using h10)
    (by change (s' 15).length=W; simp [s'])
    (by change val (s' 10)<n; simpa [s'] using h10v)
    (by change val (s' 15)<n; omega)
  rw [core,run_seq,h₁,h₂]
  change Function.update s' 16 _ 1 = _ ∧ Function.update s' 16
    (toBits W (val (s' 15)*val (s' 10)^val (s' 11)%n)) 16 = _
  simp [s',v,h15,Nat.mod_mul_mod,ModArith.toBits_lt_val (show v<2^W by omega)]

def input (L B sec n y : ℕ) (l b : List Bool) := encodeTuple [CRHash.paramsWord (params L B sec),
  toBits (L+3) n ++ toBits (L+3) y,l++b]

private theorem prepared (L B sec e n y : ℕ) (l b : List Bool) (hL : l.length=L) (hB : b.length=B) :
    let s := run (setup L B sec e) (Function.update (inputStore 0 (input L B sec n y l b)) 2 [])
    Blank19 s ∧ s 1=[] ∧ s 5=toBits (L+3) n ++ [false] ∧ s 4=toBits (L+4) 1 ∧
      s 6=l++[true,false,false,false] ∧ s 10=toBits (L+3) y ++ [false] ∧ s 11=b ∧
      s 12=toBits e.size e := by
  dsimp only
  simp only [setup,run_seq,skip]
  rw [run_skip _ (CRHash.paramsWord (params L B sec)) (encodeTuple [toBits (L+3) n ++ toBits (L+3) y,l++b]) (by simp [input,inputStore,frame_append]) _ rfl]
  rw [run_rd (o:=10) (by decide) _ (toBits (L+3) n ++ toBits (L+3) y) (encodeTuple [l++b])
    [] (by simp [frame_append]) _ (by simp; omega)]
  rw [NumberKit.run_moveN (by decide : (5:Fin 42)≠10),NumberKit.run_emitW (5:Fin 42),
    NumberKit.run_emitW (10:Fin 42)]
  rw [run_rd (o:=11) (by decide) _ (l++b) [] [] (by simp [frame_append,Prog.encodeTuple_nil])
    _ (by simp [hL,hB]),NumberKit.run_moveN (by decide : (6:Fin 42)≠11),
    NumberKit.run_emitW (6:Fin 42),NumberKit.run_emitW (12:Fin 42),NumberKit.run_emitW (4:Fin 42)]
  constructor
  · intro j hj
    have ne (i : Fin 42) (hi : i.val < 19) : j ≠ i := by intro h; subst i; omega
    simp [Function.update_of_ne (ne 4 (by decide)),Function.update_of_ne (ne 12 (by decide)),
      Function.update_of_ne (ne 6 (by decide)),Function.update_of_ne (ne 11 (by decide)),
      Function.update_of_ne (ne 10 (by decide)),Function.update_of_ne (ne 5 (by decide)),
      Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 2 (by decide)),inputStore]
  · simp [inputStore,← hL]

theorem run_hash (L B sec e n y : ℕ) (l b : List Bool) (hL : l.length=L) (hB : b.length=B)
    (hmin : 2^(L+1) ≤ n) (hn : n < 2^(L+3)) (hy : y<n) :
    (machine L B sec e).run (input L B sec n y l b) =
      PMF.pure (encodeTuple [toBits (L+3) (base l ^ e * y^val b % n)]) := by
  have hx : (input L B sec n y l b).length ≤ bound L B sec+1 := by
    simp [input,bound,skip,Prog.encodeTuple_cons,Prog.encodeTuple_nil,Prog.length_frame,hL,hB]; omega
  rw [machine,run_machB (shape L B sec e),BitString.uniformList_zero,PMF.pure_map,
    List.take_of_length_le hx]
  let s := run (setup L B sec e) (Function.update (inputStore 0 (input L B sec n y l b)) 2 [])
  obtain ⟨hb,h1,h5,h4,h6,h10,h11,h12⟩ := prepared L B sec e n y l b hL hB
  change Blank19 s at hb
  change s 1 = _ at h1
  change s 5 = _ at h5
  change s 4 = _ at h4
  change s 6 = _ at h6
  change s 10 = _ at h10
  change s 11 = _ at h11
  change s 12 = _ at h12
  have hpos : 1<n := by have : 1<2^(L+1) := Nat.one_lt_two_pow (by omega); omega
  have h6v : val (s 6) = base l := by
    rw [h6,show l++[true,false,false,false]=(l++[true])++List.replicate 3 false by simp,
      val_append_replicate]; rfl
  have h6b : base l < n := (val_lt (l++[true])).trans_le (by simpa [hL] using hmin)
  obtain ⟨out1,out16⟩ := arithmetic s hb n (L+4) hpos (by rw [pow_succ]; omega)
    (by rw [h5,RSATDF.FSI.val_pad1 hn]) (by rw [h5]; simp)
    (by rw [h6]; simp [hL]) (by rw [h4]; simp) (by rw [h10]; simp)
    (h6v.symm ▸ h6b) (by rw [h10,RSATDF.FSI.val_pad1 (hy.trans hn)]; exact hy)
    (by rw [h4,ModArith.toBits_lt_val (by exact Nat.one_lt_two_pow (by omega))])
  change PMF.pure (run (outG 1 16 (L+3)) (run core s) 1) = _
  rw [run_outG (by decide : (16:Fin 42)≠1) _ _ (by rw [out16,length_toBits]; omega)]
  simp [out1,h1,out16,ModArith.take_toBits _ _ _ (show L+3≤L+4 by omega),h6v,h12,h11,h10,
    ModArith.toBits_lt_val (Nat.lt_size_self e),RSATDF.FSI.val_pad1 (hy.trans hn),
    Prog.encodeTuple_cons,Prog.encodeTuple_nil]

end Foundations.RSAHashWords
