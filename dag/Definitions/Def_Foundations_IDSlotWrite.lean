import Definitions.Def_Foundations_IDHostSelect
/-! # Bounded in-place replacement in a stream of variable-width verifier slots -/
namespace Foundations.IDSlotWrite
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open GlueP GGMHM ElGamalM ShamirRoot
abbrev W := List Bool
def lastP (N : ℕ) : Prog 42 := frmL 41 N [3] ⨾ mvL 41 2 N
def stepP (N : ℕ) : Prog 42 := frmL 41 N [8] ⨾ .prim (.tail 1)
def code (N : ℕ) : ℕ → Prog 42
  | 0 => rdN 8 2 39 (N+1) ⨾ lastP N
  | r+1 => rdN 8 2 39 (N+1) ⨾ .ifBit 1 (stepP N ⨾ code N r) (lastP N)
theorem shape (N : ℕ) : ∀ r,(code N r).LoopFree ∧ (code N r).CoinFree := by
  have ll : (lastP N).LoopFree := ⟨lf_frmL ..,lf_mvL ..⟩
  have lc : (lastP N).CoinFree := Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_mvL ..⟩
  have sl : (stepP N).LoopFree := ⟨lf_frmL ..,trivial⟩
  have sc : (stepP N).CoinFree := Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,rfl⟩
  intro r
  induction r with
  | zero => exact ⟨⟨lf_rdN ..,ll⟩,Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,lc⟩⟩
  | succ r ih => exact ⟨⟨lf_rdN ..,⟨sl,ih.1⟩,ll⟩,Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨sc,ih.2⟩,lc⟩⟩⟩
theorem last (N : ℕ) (s : Store 42) (hw : (s 3).length≤N) (ht : (s 2).length≤N) :
    run (lastP N) s 41=s 41++frame (s 3)++s 2 := by
  rw [lastP,run_seq,run_frmL_full _ _ _ _ (by decide) (by decide) (by simpa using hw),run_mvL (by decide)]
  simp [clrL,encodeTuple_cons,encodeTuple_nil,List.take_of_length_le ht]
theorem eval (N : ℕ) : ∀ r j (s : Store 42) (l : List W),j≤r → j<l.length →
    s 1=unary j → s 2=encodeTuple l → s 8=[] → s 39=[] → (s 2).length≤N → (s 3).length≤N →
    run (code N r) s 41=s 41++encodeTuple (l.set j (s 3)) := by
  intro r
  induction r with
  | zero =>
    intro j s l hj len m w a d cap hn
    obtain rfl : j=0 := by omega
    cases l with
    | nil => simp at len
    | cons t l =>
      have tl := (HashSignS.length_dropFrame_le (s 2)).trans cap
      rw [code,run_seq,HashSignS.run_rdN_gen (by decide) (by decide) (by decide) _ _ d (by omega),last]
      all_goals simp_all [encodeTuple_cons,List.append_assoc]
  | succ r ih =>
    intro j s l hj len m w a d cap hn
    cases l with
    | nil => simp at len
    | cons t l =>
      have tl := (HashSignS.length_dropFrame_le (s 2)).trans cap
      have ht := (Cascade.PacketRoute.field_len (t::l) t (by simp)).trans (w ▸ cap)
      rw [code,run_seq,HashSignS.run_rdN_gen (by decide) (by decide) (by decide) _ _ d (by omega),run_ifBit]
      cases j with
      | zero =>
        simp only [Function.update_of_ne (by decide : (1:Fin 42)≠2),Function.update_of_ne (by decide : (1:Fin 42)≠8),m,unary,List.replicate_zero,hd,List.headD_nil,Bool.false_eq_true,ite_false]
        rw [last]
        all_goals simp_all [encodeTuple_cons,List.append_assoc]
      | succ j =>
        simp only [Function.update_of_ne (by decide : (1:Fin 42)≠2),Function.update_of_ne (by decide : (1:Fin 42)≠8),m,unary,List.replicate_succ,hd,List.headD_cons,ite_true]
        rw [run_seq,stepP,run_seq,run_frmL_full _ _ _ _ (by decide) (by decide) (by simp_all [encodeTuple_cons]),run_prim,ih j _ l (by omega) (by simpa using len)]
        all_goals simp_all [Prim.apply,clrL,unary,List.replicate_succ,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
noncomputable def stage (N r : ℕ) : Stage := ⟨parseM [1,2,3] (code N r) (N+1) (6*N+3),_,cost_parseM_le _ (shape ..).1 _ _⟩
theorem law (N r j : ℕ) (l : List W) (v : W) (hj : j≤r) (valid : j<l.length)
    (hm : j≤N) (hw : (encodeTuple l).length≤N) (hv : v.length≤N) :
    (stage N r).M.run (encodeTuple [unary j,encodeTuple l,v])=PMF.pure (encodeTuple (l.set j v)) := by
  rw [stage,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl <;> simp_all [unary] <;> omega)
    (by simp [GGM.length_encodeTuple',unary] at hw ⊢;omega)]
  rw [eval N r j _ l hj valid]
  all_goals simp [ld,updApp,hw,hv]
theorem count (N : ℕ) : ∀ r,(code N r).pcount≤(r+1)*(40*(N+1)+40) := by
  intro r
  induction r with
  | zero => simp [code,lastP,pcount,pcount_frmL,pcount_rdN,pcount_mvL];omega
  | succ r ih => simp only [code,lastP,stepP,pcount,pcount_frmL,pcount_rdN,pcount_mvL,List.length_cons,List.length_nil,Nat.succ_mul] at *;omega
end Foundations.IDSlotWrite
