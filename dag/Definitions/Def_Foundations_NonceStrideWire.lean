import Definitions.Def_Foundations_NonceStrideMultiply

namespace Foundations.NonceStrideWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing GlueP GGMHM Cslib
open NonceStrideMultiply

def B (p : Cipher.Params) (v n : ℕ) := NonceCounterWire.B p v n
def route (p : Cipher.Params) (v n L : ℕ) : Prog 42 :=
  mult n L ⨾ frmL 2 (B p v n) [24,11] ⨾ putW 3 (Cipher.paramsWord p) ⨾ frmL 41 (B p v n) [3,10,2]

theorem flags (p : Cipher.Params) (v n L : ℕ) : (route p v n L).LoopFree ∧ (route p v n L).CoinFree := by
  have a := NonceStrideMultiply.flags n L
  have b := cf_frmL (2:Fin 42) (B p v n) [24,11]
  have c := coinFree_putW (3:Fin 42) (Cipher.paramsWord p)
  have d := cf_frmL (41:Fin 42) (B p v n) [3,10,2]
  simp only [CoinFree] at *
  simp [route,LoopFree,coinFreeB,a.1,a.2,lf_frmL,loopFree_putW,b,c,d]

noncomputable def prep (p : Cipher.Params) (v n L : ℕ) :=
  parseM [9,10,11,25] (route p v n L) (B p v n) (B p v n)

theorem run (p : Cipher.Params) (v n L : ℕ) (k m x : List Bool) (hk : k.length=p.keyLen)
    (hm : Cipher.IsMsg p m) (hx : x.length=v) (hc : 2^v*L ≤ 2^n) :
    (prep p v n L).run (encodeTuple [NonceCipher.paramsWord (NonceCounterWire.params p v),k,m,x]) =
      PMF.pure (encodeTuple [Cipher.paramsWord p,k,encodeTuple [base n L x,m]]) := by
  have hl : m.length ≤ p.msgLens.sup id := Finset.le_sup (f := id) hm
  have hv : val x < 2^v := (index x v hx) ▸ (BitString.equivFin v (PRF.wordFun v x)).isLt
  have hf : L*val x < 2^n := by
    cases L with
    | zero => simp
    | succ l => exact (Nat.mul_lt_mul_of_pos_left hv (Nat.succ_pos l)).trans_le ((Nat.mul_comm ..) ▸ hc)
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by simp [B,NonceCounterWire.B,hk,hx];omega) (by simp [B,NonceCounterWire.B,GGM.length_encodeTuple',hk,hx];omega)]
  simp only [route,run_seq,run_putW]
  rw [run_mult _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hf,
    run_frmL_full 2 (B p v n) [24,11] _ (by decide) (by decide) (by simp [ld,updApp,Function.update_apply,length_toBits,B,NonceCounterWire.B];omega),
    run_frmL 41 (B p v n) [3,10,2] _ (by decide) (by decide) (by
      simp [ld,updApp,clrL,Function.update_apply,GGM.length_encodeTuple',length_toBits,B,NonceCounterWire.B,hk];omega)]
  simp [base,ld,updApp,clrL,Function.update_apply]

def budget (p : Cipher.Params) (v n L : ℕ) :=
  KM*(90*B p v n+n+L*(10*n+17)+(Cipher.paramsWord p).length+80)^2

theorem cost (p : Cipher.Params) (v n L : ℕ) : (prep p v n L).cost ≤ budget p v n L := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [route,pcount,NonceStrideMultiply.count,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
  omega

theorem det (p : Cipher.Params) (v n L : ℕ) : (prep p v n L).Deterministic := by
  apply Kit.deterministic_machineC (.prog _) _ 0 41 _
  exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(flags ..).2⟩

end Foundations.NonceStrideWire
