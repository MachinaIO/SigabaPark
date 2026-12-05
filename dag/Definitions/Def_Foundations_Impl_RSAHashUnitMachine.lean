import Definitions.Def_Foundations_Impl_RSAHashCoinTape
import Definitions.Def_Foundations_RSATDF_InvModProg
import SigabaNeoStd.Lattices.ProgAlgo.BoxProgs

/-! # A tape program for bounded unit rejection
The candidate is compared to the public modulus and tested for coprimality by
the Euclidean algorithm. Each failed trial consumes one more word of fair bits.
The fixed fallback is one. -/

namespace Foundations.RSAHashUnitMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSATDF RSATDF.Gen NumberKit RSAHashBridge

def place (i : Fin 11) : Fin 47 := ⟨i.val,by omega⟩

abbrev cmp : Cfg :=
  ⟨1,nop 0,0,0,47,map place ltP,2,3,0,0⟩

abbrev inv (W : ℕ) : Cfg :=
  ⟨1,nop 0,0,0,47,InvModP.invProg W,MRProg.reg InvModP.iA,MRProg.reg InvModP.iN,
    MRProg.reg InvModP.iFLAG,MRProg.reg InvModP.iOUT⟩

def consume (W : ℕ) : Prog NM := clr 3 ⨾ moveN 3 2 W

def accept : Prog NM := .ifBit 5 (cp 7 6) (clr 7 ⨾ .prim (.snoc 7 false))

def trial (W : ℕ) : XProg cmp.K :=
  .seq (cmp.M (consume W)) (.seq (cmp.callQ 3 0 5 8)
    (.seq ((inv W).callQ 3 0 6 8) (cmp.M accept)))

def attempts (W : ℕ) : ℕ → XProg cmp.K
  | 0 => cmp.M (clr 1 ⨾ emitW 1 (toBits W 1))
  | T+1 => .seq (trial W) (.ifBit (cmp.eM 7) (cmp.M (cp 1 3)) (attempts W T))

private theorem cmp_flag (a b : List Bool) (h : a.length=b.length) (hn : a≠[]) :
    run cmp.Q (cmp.inQ a b) cmp.f = [decide (val a < val b)] := by
  let s := cmp.inQ a b
  change run (map place ltP) s (place 0) = _
  have h₂ : s (place 2)=a := by simp [s,Cfg.inQ,cmp,place,inputStore]
  have h₃ : s (place 3)=b := by simp [s,Cfg.inQ,cmp,place,inputStore]
  rw [run_ltP_map (u:=place) (by decide) s (fun i hi => by
      have h2 : place i ≠ 2 := by rintro he; have := congrArg Fin.val he; simp [place] at this; rcases hi with hi|hi <;> simp_all <;> omega
      have h3 : place i ≠ 3 := by rintro he; have := congrArg Fin.val he; simp [place] at this; rcases hi with hi|hi <;> simp_all <;> omega
      simp [s,Cfg.inQ,cmp,inputStore,h2,h3])
    (by simpa [h₂,h₃] using h) (by simpa [h₂] using hn),Function.update_self,h₂,h₃]

private theorem run_trial (W n : ℕ) (r : Regs) (hn : 1<n) (hw : n<2^W)
    (h0 : r 0=toBits W n) (hl : W ≤ (r 2).length) :
    ∃ r', run (trial W).flat (cmp.St r) = cmp.St r' ∧
      r' 0=r 0 ∧ r' 2=(r 2).drop W ∧ r' 3=(r 2).take W ∧
      r' 7=[decide (val ((r 2).take W)<n ∧ n.Coprime (val ((r 2).take W)))] := by
  let v := (r 2).take W
  have hv : v.length=W := by simp [v,hl]
  have hne : v≠[] := by intro he; rw [he] at hv; simp at hv; subst W; simp at hw; omega
  let r₁ := Function.update (Function.update (Function.update r 3 []) 3 v) 2 ((r 2).drop W)
  have h₁ : run (consume W) r = r₁ := by simp [consume,run_seq,run_clear,run_moveN (by decide : (3:Fin NM)≠2),r₁,v]
  let r₂ := Function.update (Function.update r₁ 5 (run cmp.Q (cmp.inQ (r₁ 3) (r₁ 0)) cmp.f)) 8
    (run cmp.Q (cmp.inQ (r₁ 3) (r₁ 0)) cmp.oQ)
  let r₃ := Function.update (Function.update r₂ 6 (run (inv W).Q ((inv W).inQ (r₂ 3) (r₂ 0)) (inv W).f)) 8
    (run (inv W).Q ((inv W).inQ (r₂ 3) (r₂ 0)) (inv W).oQ)
  have h₂ : (r₁ 3).length=(r₁ 0).length := by simp [r₁,h0,hv]
  have he := cmp_flag (r₁ 3) (r₁ 0) h₂ (by simpa [r₁] using hne)
  have he' : r₃ 5=[decide (val v<n)] := by
    simpa [r₃,r₂,r₁,h0,ModArith.toBits_lt_val hw] using he
  have hvlt : val v<2^W := hv ▸ val_lt v
  have hi : r₃ 6=[decide ((val v).Coprime n)] := by
    have := (InvModP.run_invProg W (val v) n hvlt hw hn).1
    rw [← hv,toBits_val] at this
    simpa [r₃,r₂,r₁,inv,Cfg.inQ,h0,hv] using this
  have mid : run (trial W).flat (cmp.St r) = cmp.St (run accept r₃) := by
    change run (cmp.M accept).flat (run ((inv W).callQ 3 0 6 8).flat
      (run (cmp.callQ 3 0 5 8).flat (run (cmp.M (consume W)).flat (cmp.St r)))) = _
    rw [cmp.run_M,h₁,cmp.run_callQ]
    change run _ (run ((inv W).callQ 3 0 6 8).flat ((inv W).St r₂)) = _
    rw [(inv W).run_callQ]
    exact cmp.run_M accept r₃
  refine ⟨_,mid,?_⟩
  have f0 : r₃ 0=r 0 := by simp [r₃,r₂,r₁]
  have f2 : r₃ 2=(r 2).drop W := by simp [r₃,r₂,r₁]
  have f3 : r₃ 3=v := by simp [r₃,r₂,r₁]
  simp only [accept,run_ifBit,he',hd]
  change _ ∧ _ ∧ _ ∧ _ = [decide (val v<n ∧ n.Coprime (val v))]
  by_cases ht : val v<n
  · simp [ht,run_copy,hi,f0,f2,f3,(Nat.coprime_comm : (val v).Coprime n ↔ n.Coprime (val v)),v]
  · simp [ht,run_seq,run_clear,run_prim,Prim.apply,f0,f2,f3,v]


theorem run_attempts (W n : ℕ) (hn : 1<n) (hw : n<2^W) : ∀ T (r : Regs),
    r 0=toBits W n → (r 2).length=W*T →
    run (attempts W T).flat (cmp.St r) (cmp.eM 1) = toBits W (scan W n T (r 2)) := by
  intro T
  induction T with
  | zero => intro r _ _; rw [attempts,cmp.run_M]; simp [run_seq,run_clear,run_emitW,scan]
  | succ T ih =>
    intro r hn' hr
    have hl : W ≤ (r 2).length := by rw [hr,Nat.mul_succ]; omega
    obtain ⟨r',hr',h0,h2,h3,h7⟩ := run_trial W n r hn hw hn' hl
    change run (.ifBit (cmp.eM 7) (cmp.M (cp 1 3)).flat (attempts W T).flat)
      (run (trial W).flat (cmp.St r)) (cmp.eM 1) = _
    rw [hr',run_ifBit,cmp.St_eM,h7,scan]
    by_cases ht : val ((r 2).take W)<n ∧ n.Coprime (val ((r 2).take W))
    · rw [if_pos ht]
      rw [show hd [decide (val ((r 2).take W)<n ∧ n.Coprime (val ((r 2).take W)))] = true by exact decide_eq_true ht,
        if_pos rfl,cmp.run_M,run_copy,Cfg.St_eM,Function.update_self,h3]
      have := toBits_val ((r 2).take W)
      rw [List.length_take,Nat.min_eq_left hl] at this
      exact this.symm
    · simp only [ht,decide_false,hd,List.headD_cons,Bool.false_eq_true,ite_false]
      rw [ih r' (h0.trans hn') (by rw [h2,List.length_drop,hr,Nat.mul_succ]; omega),h2]

private theorem wf_call (c : Cfg) (a b f o : Fin NM) (h : c.Q.WF) :
    (c.callQ a b f o).WF := ⟨⟨trivial,trivial⟩,h,trivial,trivial,wf_clears _ _⟩

private theorem cf_call (c : Cfg) (a b f o : Fin NM) (h : c.Q.CoinFree) :
    (c.callQ a b f o).CoinFree := by
  have hh := cf_clears (c.eM 0) (List.ofFn c.eQ)
  simp only [Prog.CoinFree] at hh h
  simp [Cfg.callQ,XProg.CoinFree,XProg.coinFreeB,Prog.coinFreeB,h,hh]

theorem wf_attempts (W : ℕ) : ∀ T, (attempts W T).WF
  | 0 => ⟨trivial,wf_emitW _ _⟩
  | T+1 => ⟨⟨⟨trivial,wf_moveN _ _ _⟩,wf_call cmp _ _ _ _ (WF.map (by decide) Prog.wf_ltP),
      wf_call (inv W) _ _ _ _ (InvModP.wf_invProg W),trivial,trivial,trivial⟩,trivial,wf_attempts W T⟩

theorem cf_attempts (W : ℕ) : ∀ T, (attempts W T).CoinFree
  | 0 => by
    have h := coinFree_emitW (1 : Fin NM) (toBits W 1)
    simpa [attempts,Cfg.M,XProg.CoinFree,XProg.coinFreeB,Prog.CoinFree,Prog.coinFreeB,clr] using h
  | T+1 => by
    have h₁ := cf_call cmp 3 0 5 8 (show cmp.Q.CoinFree by rfl)
    have h₂ := cf_call (inv W) 3 0 6 8 (InvModP.coinFree_invProg W)
    have h₃ := coinFree_moveN (3 : Fin NM) 2 W
    have h₄ := cf_attempts W T
    simp only [XProg.CoinFree,Prog.CoinFree] at *
    simp [attempts,trial,accept,consume,Cfg.M,XProg.coinFreeB,Prog.coinFreeB,clr,cp,h₁,h₂,h₃,h₄]

def program (W T : ℕ) : XProg cmp.K :=
  .seq (cmp.M (DHM.coinsP 2 9 (W*T))) (attempts W T)

noncomputable def machine (W T : ℕ) : Machine :=
  (program W T).toMachineB (cmp.eM 0) (cmp.eM 1) (W-1)

theorem run_machine (W T n : ℕ) (hn : 1<n) (hw : n<2^W) :
    (machine W T).run (toBits W n) = (unitLoop W n T).map (toBits W) := by
  rw [machine,XProg.run_toMachineB _ (show (program W T).WF from ⟨DHM.wf_coinsP _ _ _,wf_attempts W T⟩),
    List.take_of_length_le (by simp; omega),cmp.inputStore_St,program,cmp.law_seqX,cmp.law_M,
    DHM.law_coinsP (by decide) _ _ (by simp [inputStore]),PMF.map_comp,PMF.bind_map]
  simp only [Function.comp_def,XProg.law_eq_run_flat_cf _ (cf_attempts W T),PMF.bind_pure_comp,
    PMF.map_comp,←unitLoop_word]
  rw [show ∀ (μ : PMF (List Bool)) (f : List Bool → Store cmp.K),
    (μ.bind fun x => PMF.pure (f x)) = μ.map f from fun μ f => PMF.bind_pure_comp f μ,PMF.map_comp]
  refine Cfg.map_congr_supp _ _ _ (fun r hr => ?_)
  have hl := BitString.length_of_mem_support_uniformList hr
  simp only [Function.comp_apply]
  let rs := Function.update (inputStore (0:Fin NM) (toBits W n)) 2 r
  have h₀ : rs 0=toBits W n := by simp [rs,inputStore]
  have h₂ : rs 2=r := by simp [rs]
  simpa [rs,inputStore,h₂] using run_attempts W n hn hw T rs h₀ (by simpa [h₂] using hl)

end Foundations.RSAHashUnitMachine
