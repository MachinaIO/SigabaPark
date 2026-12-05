import Definitions.Def_Foundations_Impl_RSAHashUnitMachine
import Definitions.Def_Foundations_RSATDF_GenDesc

set_option maxRecDepth 4096

namespace Foundations.RSAHashUnitMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF RSATDF.Gen RSATDF.Gen.Cfg NumberKit DHM

def invBudget (W : ℕ) := (2015 + tbC InvModP.main * 21^tbD InvModP.main + InvModP.main.size) *
  (W+1)^(tbD InvModP.main+2)

def storeBound (W T : ℕ) := 4*(W*T)+W+invBudget W+2

private def lens (W D : ℕ) : Fin NM → ℕ := Function.update (fun _ => D) 0 W
private def narrowed (W D : ℕ) := Function.update (lens W D) 3 W

private theorem lens_le {W D : ℕ} (h : W≤D) (j) : lens W D j ≤ D := by
  simp only [lens,Function.update_apply]; split_ifs <;> omega

private theorem nar_le {W D : ℕ} (h : W≤D) (j) : narrowed W D j ≤ lens W D j := by
  by_cases hj : j=3
  · subst j; simpa [narrowed,lens] using h
  · simp [narrowed,hj]

def charge (B N : ℕ) := N*(2*(B+N)+5)
def callTime (D t : ℕ) := 2*(2*(D+2)+5)+t+50*(2*(D+50)+5)
def trialTime (W D : ℕ) := charge D (2*W+2) + callTime D (tbC cmp.Q*(W+1)^tbD cmp.Q) +
  callTime D (invBudget W) + charge D 4

private theorem trial_bound (W D : ℕ) (hw : W≤D) (hd : 1≤D) (hi : invBudget W≤D) :
    cmp.HX (trial W) (lens W D) (lens W D) (trialTime W D) := by
  have h₁ : cmp.HX (cmp.M (consume W)) (lens W D) (narrowed W D) (charge D (2*W+2)) := by
    refine HX_mono (HX_M_lf (consume W) ⟨trivial,lf_moveN' _ _ _⟩ (lens_le hw) ?_) le_rfl le_rfl ?_
    · intro j
      have hh := lenBoundT_moveN (by decide : (3:Fin NM)≠2) W (Function.update (lens W D) 3 0) j
      simpa only [consume,clr,Prog.lenBoundT,Prim.lenT,Function.update_self,zero_add,Function.update_idem,narrowed] using hh
    · simp [charge,consume,pcount,clr,pcount_moveN']; ring_nf; rfl
  have call {t : ℕ} {c : Cfg} (hk : c.kP=1) (hk' : c.kQ=47) {f : Fin NM} (hf : f≠0 ∧ f≠3)
      (ht : timeBound c.Q W ≤ t) (hl : lenBound c.Q W ≤ D) :
      c.HX (c.callQ 3 0 f 8) (narrowed W D) (narrowed W D) (callTime D t) := by
    refine HX_mono (HX_callQ (c:=c) (a1:=3) (a2:=0) (flag:=f) (out:=8) (L:=W)
      (by simp [narrowed]) (by simp [narrowed,lens])
      (fun j => (nar_le hw j).trans (lens_le hw j)) hw hl) le_rfl ?_ ?_
    · intro j
      by_cases h8 : j=8
      · subst j; simpa [narrowed,lens] using hl
      by_cases hj : j=f
      · subst j
        simp [h8,narrowed,lens,hf.1,hf.2,hl]
      · simp [h8,hj]
    · dsimp [callTime]; rw [show c.kQ+3 = 50 by omega]; omega
  have h₂ := call (c:=cmp) rfl rfl (f:=5) (by decide)
    (timeBound_le cmp.Q (by rfl) W) ((lenBound_eq cmp.Q (by rfl) W).le.trans hw)
  have b := InvModP.bounds_invProg W
  change timeBound (inv W).Q W+lenBound (inv W).Q W+(inv W).Q.size ≤ invBudget W at b
  have h₃ := call (c:=inv W) rfl rfl (f:=6) (by decide) (show timeBound (inv W).Q W ≤ invBudget W by omega)
    (show lenBound (inv W).Q W≤D by omega)
  have h₄ : cmp.HX (cmp.M accept) (narrowed W D) (lens W D) (charge D 4) := by
    refine HX_mono (HX_M_lf accept (by exact ⟨trivial,trivial,trivial⟩)
      (fun j => (nar_le hw j).trans (lens_le hw j)) ?_) le_rfl le_rfl ?_
    · intro j
      by_cases h7 : j=7
      · subst j; simp [accept,cp,clr,Prog.lenBoundT,Prim.lenT,narrowed,lens,hd]
      · simp [accept,cp,clr,Prog.lenBoundT,Prim.lenT,h7,nar_le hw j]
    · change charge D 4 ≤ charge D 4; rfl
  simpa only [trial,trialTime,Nat.add_assoc] using HX_seq h₁ (HX_seq h₂ (HX_seq h₃ h₄))

def scanTime (W D T : ℕ) := charge D (W+2)+T*(trialTime W D+charge D 1+1)

private theorem scan_bound (W D : ℕ) (hw : W≤D) (hd : 1≤D) (hi : invBudget W≤D) :
    ∀ T, cmp.HX (attempts W T) (lens W D) (lens W D) (scanTime W D T)
  | 0 => by
    refine HX_mono (HX_M_lf (clr 1 ⨾ emitW 1 (toBits W 1)) ⟨trivial,lf_emitW _ _⟩ (lens_le hw) ?_) le_rfl le_rfl ?_
    · intro j
      by_cases hj : j=1
      · subst j; simp [Prog.lenBoundT,clr,Prim.lenT,lenBoundT_emitW,lens,hw]
      · simp [Prog.lenBoundT,clr,Prim.lenT,lenBoundT_emitW,hj]
    · simp [scanTime,charge,pcount,clr,pcount_emitW]; ring_nf; rfl
  | T+1 => by
    have hcp : cmp.HX (cmp.M (cp 1 3)) (lens W D) (lens W D) (charge D 1) := by
      refine HX_M_lf (cp 1 3) trivial (lens_le hw) ?_
      intro j; by_cases h : j=1 <;> simp [cp,Prog.lenBoundT,Prim.lenT,Function.update_apply,h,lens]
    have htr := trial_bound W D hw hd hi
    have ih := scan_bound W D hw hd hi T
    intro a ha
    obtain ⟨hL,ht⟩ := htr a ha
    obtain ⟨hL',ht'⟩ := ih _ hL
    obtain ⟨hC,hct⟩ := hcp _ hL
    constructor
    · exact fun j => max_le (hC j) (hL' j)
    · change XProg.timeBoundT (trial W) a + (max _ _ + 1) ≤ _
      simp only [scanTime,Nat.succ_mul] at *
      omega


def stateBound (W T : ℕ) :=
  60*(3*(W*T)+1)+60*(W+2)+T*(60*(2*W+2)+invBudget W+10000)

def budget (W T : ℕ) :=
  let D := storeBound W T
  let S := stateBound W T+W+5
  2*W+2+charge W (3*(W*T)+1)+scanTime W D T+2*D+2+
    6*S*3^(87:ℕ)*(4+4*87+S)

private theorem states_le (W T : ℕ) : (program W T).size ≤ stateBound W T := by
  have hco := cmp.size_callQ 3 0 5 8
  have hin := (inv W).size_callQ 3 0 6 8
  have hq : cmp.Q.size=1306 := by rw [show cmp.Q = map place ltP from rfl,Prog.size_map,(bounds_ltP 0).2.2]
  have hi := InvModP.bounds_invProg W
  change _ + _ + (inv W).Q.size ≤ invBudget W at hi
  have hcon := cmp.size_M_lf (consume W) (show (consume W).LoopFree from ⟨trivial,lf_moveN' _ _ _⟩)
  have hac := cmp.size_M_lf accept (show accept.LoopFree from ⟨trivial,trivial,trivial⟩)
  have hc : pcount (consume W)=2*W+2 := by simp [consume,clr,pcount,pcount_moveN']; omega
  have htrial : (trial W).size ≤ 60*(2*W+2)+invBudget W+9900 := by
    change (cmp.M (consume W)).size + ((cmp.callQ 3 0 5 8).size + (((inv W).callQ 3 0 6 8).size+
      (cmp.M accept).size)) ≤ _
    change _ ≤ cmp.Q.size+60*(47+5) at hco
    change _ ≤ (inv W).Q.size+60*(47+5) at hin
    change _ ≤ 60*4 at hac
    rw [hc] at hcon
    omega
  have hsc : ∀ t, (attempts W t).size ≤ 60*(W+2)+t*(60*(2*W+2)+invBudget W+10000) := by
    intro t
    induction t with
    | zero =>
      have := cmp.size_M_lf (clr 1 ⨾ emitW 1 (toBits W 1)) ⟨trivial,lf_emitW _ _⟩
      simpa [attempts,clr,pcount,pcount_emitW,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using this
    | succ t ih =>
      have hcp := cmp.size_M_lf (cp 1 3) trivial
      change _ ≤ 60*1 at hcp
      rw [attempts,XProg.size_seq,XProg.size_ifBit,Nat.succ_mul t _]
      omega
  have hr := cmp.size_M_lf (coinsP 2 9 (W*T)) (lf_coinsP _ _ _)
  rw [pcount_coinsP] at hr
  simpa only [program,XProg.size_seq,stateBound,Nat.add_assoc] using Nat.add_le_add hr (hsc T)

theorem cost (W T : ℕ) (hw : 0<W) : (machine W T).cost ≤ budget W T := by
  let D := storeBound W T
  let N := 3*(W*T)+1
  have hD : W+N ≤ D := by simp [D,N,storeBound]; omega
  have hi : invBudget W≤D := by simp [D,storeBound]; omega
  have pre : cmp.HX (cmp.M (coinsP 2 9 (W*T))) (fun _ => W) (lens W D) (charge W N) := by
    refine HX_mono (HX_M_lf _ (lf_coinsP _ _ _) (B:=W) (fun _ => le_rfl) ?_) le_rfl le_rfl ?_
    · intro j
      by_cases hj : j=0
      · subst j
        have pres : ∀ t, (coinsP (2:Fin NM) 9 t).Preserves 0 := by
          intro t; induction t with
          | zero => simp [DHM.coinsP,Prog.Preserves,Prim.writes]
          | succ t ih => simp [DHM.coinsP,Prog.Preserves,Prim.writes,ih]
        rw [Prog.lenBoundT_of_preserves _ _ (pres _)]; simp [lens]
      · have hl := (Prog.lenBoundT_const_le (coinsP (2:Fin NM) 9 (W*T)) W j).trans
          (lenBound_le_pcount _ (lf_coinsP _ _ _) _)
        rw [pcount_coinsP] at hl
        simpa [lens,hj] using hl.trans hD
    · rw [pcount_coinsP]; rfl
  have hb : Prog.inputBound (cmp.eM 0) ((W-1)+1) ≤ cmp.vec (fun _ => W) := by
    intro j; simp only [Prog.inputBound,Function.update_apply]
    split_ifs with h
    · subst j; rw [cmp.vec_eM]; omega
    · exact Nat.zero_le _
  obtain ⟨h₁,h₂⟩ := HX_seq pre (scan_bound W D (by omega) (by omega) hi T) _ hb
  have hout := h₁ (cmp.eM 1)
  rw [cmp.vec_eM] at hout
  have ht : (machine W T).time ≤ 2*W+2+charge W N+scanTime W D T+2*D+2 := by
    change _ ≤ _ at h₂
    change XProg.totalTimeB (program W T) _ _ (W-1) ≤ _
    unfold XProg.totalTimeB
    change XProg.timeBoundT (program W T) _ ≤ _ at h₂
    change XProg.lenBoundT (program W T) _ (cmp.eM 1) ≤ lens W D 1 at hout
    simp [lens] at hout
    omega
  let S := stateBound W T+W+5
  have hs : (program W T).size+(W-1+3)+2 ≤ S := by have := states_le W T; dsimp [S]; omega
  have hd : (machine W T).descLen ≤ 6*S*3^(87:ℕ)*(4+4*87+S) := by
    rw [machine,XProg.descLen_toMachineB,XProg.card_state]
    have sz : Nat.size ((program W T).size+(W-1+3)+2) ≤ S :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans hs
    change 6*((program W T).size+(W-1+3)+2)*3^87*3^0*Machine.entryBits 87 _ 0 ≤ _
    simp only [pow_zero,mul_one]
    gcongr
    unfold Machine.entryBits
    simp only [Nat.size_zero]; omega
  exact Nat.add_le_add ht hd

end Foundations.RSAHashUnitMachine
