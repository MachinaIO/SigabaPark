import Definitions.Def_Foundations_MultiKeyDrawTape
import Definitions.Def_Foundations_CTR_RedFinal
import Definitions.Def_Foundations_EtM_RedCost

/-! Validate an arbitrary adaptive left-or-right request and prepare the
selected runtime message for independent-key encryption (Boneh–Shoup 5.1). -/
namespace Foundations.MultiKeyQueryTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP EtMR EtMM ElGamalM

def N (p : Cipher.Params) := 8*(Lq p.msgLens+3)
def packet (m : Option (List Bool)) := encodeTuple [encodeTuple [m.getD []],EtMM.flagW m.isSome]

def start (p : Cipher.Params) : Prog 42 :=
  mvL 39 0 (Lq p.msgLens+1) ⨾ .prim (.clear 0) ⨾ putW 2 [true]

def good (p : Cipher.Params) (b : Bool) : Prog 42 :=
  CTRR.stB1 b 0 (N p) ⨾ .prim (.clear 7) ⨾ .prim (.clear 41) ⨾ frmL 7 (N p) [30] ⨾ putW 8 [true] ⨾ frmL 41 (N p) [7,8]

noncomputable def code (p : Cipher.Params) (b : Bool) : Prog 42 :=
  start p ⨾ stA (N p) (maxL p.msgLens) 0 (p.msgLens.sort (· ≤ ·)) ⨾
  .ifBlank 29 (putW 41 (packet none)) (good p b)

theorem flags (p : Cipher.Params) (b : Bool) : (code p b).LoopFree ∧ (code p b).CoinFree := by
  have a := cf_mvL (39:Fin 42) 0 (Lq p.msgLens+1)
  have c := coinFree_putW (2:Fin 42) [true]
  have d := cf_stA (N p) (maxL p.msgLens) 0 (p.msgLens.sort (· ≤ ·))
  have e := coinFree_putW (41:Fin 42) (packet none)
  have f := CTRR.cf_stB1 b 0 (N p)
  have g := cf_frmL (7:Fin 42) (N p) [30]
  have h := coinFree_putW (8:Fin 42) [true]
  have j := cf_frmL (41:Fin 42) (N p) [7,8]
  simp only [CoinFree] at *
  simp [code,start,good,LoopFree,coinFreeB,loopFree_putW,lf_mvL,lf_stA,CTRR.lf_stB1,lf_frmL, *]

theorem start_run (p : Cipher.Params) (q : List Bool) :
    run (start p) (inputStore 0 q) = Function.update (lv [] [true]) 39 (q.take (Lq p.msgLens+1)) := by
  funext i
  simp only [start,run_seq,run_mvL (by decide : (39:Fin 42) ≠ 0),run_prim,run_putW,Prim.apply]
  simp [lv,inputStore,Function.update_apply]
  split_ifs <;> simp_all

noncomputable def machine (p : Cipher.Params) (b : Bool) (T : ℕ) := boundedM (code p b) T

theorem law (p : Cipher.Params) (b : Bool) (T : ℕ) (q : List Bool) (hq : q.length ≤ T) :
    (machine p b T).run q = PMF.pure (packet (CPACipher.lorPair p b q)) := by
  let z := q.take (Lq p.msgLens+1)
  have hz : z.length < N p := by simp [z,N];omega
  let V := vA (maxL p.msgLens) 0 p.msgLens [true] z
  have hg : gA (maxL p.msgLens) p.msgLens [true] z = (CPACipher.lorPair p b q).isSome := by
    dsimp only [z]
    rw [gA_eq p q [true] _ le_rfl,← CTRR.lorPair_isSome p b q]
    simp
  rw [machine,run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (by omega : q.length≤T+1),
    code,run_seq,start_run,run_seq,run_stA _ _ _ _ _ _ hz]
  change PMF.pure (run (.ifBlank 29 _ _) V 41) = _
  cases ha : CPACipher.lorPair p b q with
  | none =>
    rw [run_ifBlank,if_pos (by simp [V,vA,hg,ha,EtMM.flagW]),run_putW]
    simp
  | some msg =>
    obtain ⟨x,y,hxy,hx,hy,hmsg⟩ := CTRR.lorPair_some p ha
    have ok : (CPACipher.lorPair p false q).isSome := by rw [← CTRR.lorPair_isSome p b q,ha];rfl
    have zq : z=q := take_eq_of_valid p q ok
    have v36 : V 36 = MultiTapeTM.frame (encodeTuple [x,y]) := by
      simp only [V,vA];simp [hg,ha];rw [zq,hxy]
    have blanks : ∀ i : Fin 42, i ≠ 2 → i ≠ 29 → i ≠ 36 → V i=[] := by
      intro i hi hj hk
      simp [V,vA,hi,hj,hk]
    have hq' : (encodeTuple [x,y]).length < N p := hxy ▸ (zq ▸ hz)
    have hx' := le_maxL p.msgLens hx
    have hy' := le_maxL p.msgLens hy
    have hm : msg.length ≤ maxL p.msgLens := by rw [hmsg];split <;> assumption
    have h30 := (CTRR.run_stB1 0 (N p) b V x y v36 blanks hq' (by unfold N Lq;omega) (by unfold N Lq;omega)).1
    rw [← hmsg] at h30
    rw [run_ifBlank,if_neg (by simp [V,vA,hg,ha,EtMM.flagW])]
    simp only [good,run_seq,run_putW,run_prim,Prim.apply]
    rw [run_frmL_full 7 (N p) [30] _ (by decide) (by decide) (by simp [Function.update_apply,h30];unfold N Lq;omega),
      run_frmL 41 (N p) [7,8] _ (by decide) (by decide) (by simp [h30,clrL,Function.update_apply,GGM.length_encodeTuple'];unfold N Lq;omega)]
    simp [h30,clrL,Function.update_apply,packet,EtMM.flagW]

def bound (p : Cipher.Params) (T : ℕ) :=
  (KM+6*3^42*65*241)*(T+200*N p+maxL p.msgLens+
    ((p.msgLens.sort (· ≤ ·)).map (· + 11)).sum+400)^2

theorem cost (p : Cipher.Params) (b : Bool) (T : ℕ) : (machine p b T).cost ≤ bound p T := by
  apply (cost_boundedM_le _ (flags ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := pcount_stA (N p) (maxL p.msgLens) 0 (p.msgLens.sort (· ≤ ·))
  simp only [code,start,good,CTRR.stB1,pcount,pcount_putW,pcount_mvL,pcount_rdN,pcount_pairP,
    pcount_frmL,DHM.pcount_emitW,List.length_replicate,List.length_cons,List.length_nil]
  have e : (packet none).length=4 := by decide
  rw [e]
  unfold N at *
  omega

end Foundations.MultiKeyQueryTape
