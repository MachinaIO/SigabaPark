import Definitions.Def_Foundations_Impl_RSAHashSetupCost

/-! # Recovering an RSA trapdoor from runtime prime factors
The input holds the two fixed-width factors. The flags tell the key finalizer
to consume those factors. It computes their product, Euler's totient, and the
inverse of the public exponent and emits the standard RSA public/private pair. -/
namespace Foundations.RSAHashFactorKey
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF RSATDF.MachCommon RSATDF.Gen RSATDF.Gen.Cfg NumberKit DHM

def load (l : ℕ) : Prog NM :=
  moveN rPR rIN l ⨾ moveN rQR rIN l ⨾ .prim (.snoc rFDP true) ⨾ .prim (.snoc rFDQ true)

def program (c : Cfg) (l W e : ℕ) : XProg c.K :=
  .seq (c.M (load l)) (c.fin l W (toBits W e) (0,0))

noncomputable def machine (rp : RSA.Params) (bs : Finset ℕ) : Machine :=
  let c := RSAHashSetupMachine.cfg rp bs
  (program c rp.primeBits (dWidth rp) rp.e).toMachineB (c.eM rIN) (c.eM rOUT) (2*rp.primeBits)

private theorem law (c : Cfg) (l W e p q : ℕ) (hs : c.Spec l W) (hl : 3≤l) (hW : 2*l+1≤W)
    (he : e<2^W) (hpq : (p,q)∈RSA.primePairs l e) :
    ((program c l W e).toMachineB (c.eM rIN) (c.eM rOUT) (2*l)).run (toBits l p ++ toBits l q) =
       PMF.pure (encodeTuple [toBits (2*l) (p*q),toBits (2*l) (p*q) ++ toBits W (c.dOf W e (p,q))]) := by
  have h₁ : (load l).WF := ⟨wf_moveN ..,wf_moveN ..,trivial,trivial⟩
  have h₂ : (load l).CoinFree := by
    simp only [load,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true]
    exact ⟨coinFree_moveN ..,coinFree_moveN ..,trivial,trivial⟩
  have cf : (program c l W e).CoinFree := by
    change ((load l).coinFreeB && (c.fin l W (toBits W e) (0,0)).coinFreeB)=true
    exact Bool.and_eq_true_iff.mpr ⟨h₂,c.cf_fin _ _ _ _ hs.cfQ⟩
  rw [XProg.run_toMachineB _ (show (program c l W e).WF from ⟨h₁,c.wf_fin _ _ _ _ hs.wfQ⟩),
    List.take_of_length_le (by simp;omega),c.inputStore_St,XProg.law_eq_run_flat_cf _ cf,PMF.pure_map]
  change PMF.pure (run _ (run (c.M (load l)).flat _) _) = _
  rw [c.run_M]
  apply congrArg PMF.pure
  let r := run (load l) (inputStore rIN (toBits l p ++ toBits l q))
  have t : (toBits l p ++ toBits l q).take l = toBits l p := by simpa using List.take_append_length (l₁:=toBits l p) (l₂:=toBits l q)
  have d : (toBits l p ++ toBits l q).drop l = toBits l q := by simpa using List.drop_append_length (l₁:=toBits l p) (l₂:=toBits l q)
  have clean : Blank23 r := by
    intro j hj
    have neq (z : Fin NM) (hz : z.val<23) : j≠z := by rintro rfl;omega
    simp [r,load,run_seq,run_prim,Prim.apply,run_moveN (by decide : rPR≠rIN),
      run_moveN (by decide : rQR≠rIN),inputStore,neq _ (by decide : rFDQ.val<23),
      neq _ (by decide : rFDP.val<23),neq _ (by decide : rIN.val<23),
      neq _ (by decide : rPR.val<23),neq _ (by decide : rQR.val<23)]
  apply c.run_fin_out (0,0) hs hl hW he r clean _ hpq
  all_goals simp (config := {decide := true}) [r,load,run_seq,run_prim,Prim.apply,run_moveN (by decide : rPR≠rIN),
    run_moveN (by decide : rQR≠rIN),inputStore,t,d,List.take_of_length_le,Function.update_apply]

theorem run_machine (rp : RSA.Params) (bs : Finset ℕ) (p q : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ b∈bs,b<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) :
    let l := rp.primeBits
    let W := dWidth rp
    let d := (RSAHashSetupMachine.cfg rp bs).dOf W rp.e (p,q)
    (machine rp bs).run (toBits l p ++ toBits l q) =
       PMF.pure (encodeTuple [toBits (2*l) (p*q),toBits (2*l) (p*q) ++ toBits W d]) ∧
         rp.e*d%((p-1)*(q-1))=1 := by
  obtain ⟨hl,hW,he⟩ := width_facts rp ha
  have hs := RSAHashSetupMachine.cfg_spec rp bs hg hb
  exact ⟨law (RSAHashSetupMachine.cfg rp bs) rp.primeBits (dWidth rp) rp.e p q hs hl hW he hpq,((RSAHashSetupMachine.cfg rp bs).dOf_spec rp ha hs (p,q) hpq).2⟩

def budget (l W : ℕ) :=
  let D := 2*l+1+(4*l+4)+W+RSAHashUnitMachine.invBudget W
  let Y := D+16*l+9*W+94
  let S := 60*(4*l+4)+RSAHashUnitMachine.invBudget W+60*47+60*(16*l+9*W)+21000+2*l+5
  (2*(2*l+1)+2) + (4*l+4)*(2*D+5) + 20000*Y^3 + (2*Y+2) +
    6*S*3^133*(4+4*133+S)

theorem cost (rp : RSA.Params) (bs : Finset ℕ) :
    (machine rp bs).cost ≤ budget rp.primeBits (dWidth rp) := by
  let c := RSAHashSetupMachine.cfg rp bs
  let l := rp.primeBits
  let W := dWidth rp
  let ew := toBits W rp.e
  let N := 4*l+4
  let D := 2*l+1+N+W+RSAHashUnitMachine.invBudget W
  let Y := D+16*l+9*W+94
  let S := 60*N+RSAHashUnitMachine.invBudget W+60*47+60*(16*l+9*W)+21000+2*l+5
  have hl : (load l).LoopFree := ⟨lf_moveN' ..,lf_moveN' ..,trivial,trivial⟩
  have pc : pcount (load l)=N := by simp [load,pcount,pcount_moveN',N]; omega
  have hq : timeBound c.Q W + lenBound c.Q W + c.Q.size ≤ RSAHashUnitMachine.invBudget W :=
    InvModP.bounds_invProg _
  have hew : ew.length=W := length_toBits .. 
  have h1 := pcount_finA1 l W (0,0)
  have h2 := pcount_finA2 l W
  have h3 := pcount_finA3 W ew
  have h4 := pcount_outP l W
  rw [hew] at h3
  have hload : c.HX (c.M (load l)) (fun _ => 2*l+1) (fun _ => D) (N*(2*D+5)) := by
    apply HX_mono (HX_M_lfc (load l) hl (A:=fun _=>2*l+1) (fun _=>le_rfl)) le_rfl
    · intro _; dsimp [D]; omega
    · rw [pc]; gcongr; dsimp [D];omega
  have hf' := c.HX_fin (ℓ:=l) (B:=D) (0,0) ew hew (by dsimp [D];omega) (by dsimp [D];omega)
  have htfin := c.tFin_le (ℓ:=l) (W:=W) (B:=D) (Y:=Y) (0,0) ew
    (by have : c.kQ=47 := rfl;dsimp [Y];omega) (by dsimp [Y,D];omega) (by dsimp [Y];omega)
  have hinit : inputBound (c.eM rIN) (2*l+1) ≤ c.vec (fun _=>2*l+1) := by
    intro j; simp only [inputBound,Function.update_apply]
    split_ifs with h
    · subst j;rw [c.vec_eM]
    · exact Nat.zero_le _
  obtain ⟨hout,ht⟩ := HX_seq hload hf' _ hinit
  have ho := hout (c.eM rOUT)
  rw [c.vec_eM] at ho
  let P := program c l W rp.e
  have tm : (machine rp bs).time ≤ (2*(2*l+1)+2)+N*(2*D+5)+20000*Y^3+(2*Y+2) := by
    change XProg.timeBoundT P _ ≤ _ at ht
    change XProg.lenBoundT P _ (c.eM rOUT) ≤ _ at ho
    change XProg.totalTimeB P (c.eM rIN) (c.eM rOUT) (2*l) ≤ _
    unfold XProg.totalTimeB
    have out : D+pcount (finA1 l W (0,0))+pcount (finA2 l W)+pcount (outP l W) ≤ Y := by dsimp [Y];omega
    omega
  have ss := c.size_M_lf (load l) hl
  rw [pc] at ss
  have sf := c.size_fin l W ew (0,0)
  rw [hew] at sf
  have st : P.size+(2*l+3)+2≤S := by
    change (c.M (load l)).size+(c.fin l W ew (0,0)).size+(2*l+3)+2≤S
    have : c.kQ=47 := rfl
    dsimp [S];omega
  have hd : (machine rp bs).descLen ≤ 6*S*3^133*(4+4*133+S) := by
    rw [machine,XProg.descLen_toMachineB,XProg.card_state]
    change 6*(P.size+(2*l+3)+2)*3^133*3^0*Machine.entryBits 133 (P.size+(2*l+3)+2) 0 ≤ _
    simp only [pow_zero,mul_one]
    have sz : Nat.size (P.size+(2*l+3)+2) ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans st
    gcongr
    unfold Machine.entryBits; simp only [Nat.size_zero]; omega
  exact Nat.add_le_add tm hd

end Foundations.RSAHashFactorKey
