import Definitions.Def_Foundations_NonceRouteCheck
import Definitions.Def_Foundations_ElGamal_EncKit

namespace Foundations.NonceRouteMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM NonceRouteGrammar NonceRouteCheck
abbrev W := List Bool

def capacity (p : AEAD.Params) (T : ℕ) := T*(2*p.nonceLen+1)
def inputCap (p : AEAD.Params) (T : ℕ) := 2*(capacity p T+T)+2

def core (p : AEAD.Params) (priv : Bool) (T : ℕ) : Prog 6 :=
  .prim (.copy 3 2) ⨾ RejectionAdmission.room (p.nonceLen+1) T ⨾
    .ifBit 4 (.prim (.clear 5) ⨾ check p priv (T+1) T) (Prog.nop 4)

def program (p : AEAD.Params) (priv : Bool) (T : ℕ) : Prog 6 :=
  rdN 2 0 5 (capacity p T+1) ⨾ rdN 1 0 5 (T+1) ⨾ .prim (.copy 0 1) ⨾ core p priv T

noncomputable def machine (p : AEAD.Params) (priv : Bool) (T : ℕ) :=
  let P := program p priv T
  Kit.machineC (.prog P) 0 4 (XProg.totalTimeT (.prog P) 0 4 (inputCap p T))

theorem storage (n : ℕ) (us : List W) (h : ∀ w ∈ us, w.length=n) :
    (encodeTuple us).length=us.length*(2*n+1) := by
  induction us with
  | nil => simp [encodeTuple_nil]
  | cons w us ih =>
    rw [encodeTuple_cons,List.length_append,length_frame,h w (by simp),ih (by intro z hz; exact h z (by simp [hz]))]
    simp [Nat.succ_mul]; omega

open Classical in
theorem core_run (p : AEAD.Params) (priv : Bool) (T : ℕ) (q : W) (us : List W) (s : Store 6)
    (hq : s 0=q) (h2 : s 2=encodeTuple us) (h5 : s 5=[]) (hl : q.length≤T) (hn : ∀ w ∈ us,w.length=p.nonceLen) :
    (core p priv T).run s 4 = if us.length<T ∧ allowed p priv q us then [true] else [] := by
  let v := (Prim.copy 3 2).apply s
  let z := (RejectionAdmission.room (p.nonceLen+1) T).run v
  have hh := RejectionAdmission.room_result (p.nonceLen+1) T us v (by simp [v,Prim.apply,h2])
    (by simp [v,Prim.apply,h5]) (by intro w hw; rw [hn w hw]; omega)
  change z 4 = _ at hh
  have keep (i : Fin 6) (hi : i=0 ∨ i=2) : z i = v i := run_eq_of_preserves _
    (RejectionAdmission.room_cf ..) (RejectionAdmission.room_pres _ _ _ hi) v
  change (if hd (z 4) then (check p priv (T+1) T).run ((Prim.clear 5).apply z) else (Prog.nop 4).run z) 4 = _
  by_cases room : us.length<T
  · simp only [hh,room,ite_true,hd,List.headD_cons,true_and]
    exact NonceRouteCheck.law _ _ _ _ q us _ (by simp [Prim.apply,keep 0 (Or.inl rfl),v,hq])
      (by simp [Prim.apply,keep 2 (Or.inr rfl),v,h2]) (by simp [Prim.apply]) (by omega) room.le hn
  · simp [hh,room,hd,run_nop]

theorem shapes_last (B k : ℕ) : (last B k).LoopFree ∧ (last B k).CoinFree := by
  induction k with
  | zero => exact ⟨⟨trivial,lf_rdN ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,cf_rdN ..⟩⟩
  | succ n ih => exact ⟨⟨trivial,lf_rdN ..,ih.1⟩,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,ih.2⟩⟩⟩

theorem shapes_prog (p : AEAD.Params) (priv : Bool) (T : ℕ) :
    (program p priv T).LoopFree ∧ (program p priv T).CoinFree := by
  have lf : (fresh (T+1) (k priv) p.nonceLen T).LoopFree :=
    ⟨trivial,(shapes_last ..).1,PKE.HybridRelay.scan_lf ..,trivial,loopFree_putW ..⟩
  have cf : (fresh (T+1) (k priv) p.nonceLen T).CoinFree := by
    simp only [fresh,NonceRouteCheck.flip,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
    exact ⟨trivial,(shapes_last ..).2,PKE.HybridRelay.scan_coinFree ..,trivial,coinFree_putW ..⟩
  have lc : (check p priv (T+1) T).LoopFree := ⟨scan_lf _,lf,trivial⟩
  have cc : (check p priv (T+1) T).CoinFree := by
    simp only [check,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]; exact ⟨scan_cf _,cf,rfl⟩
  refine ⟨⟨lf_rdN ..,lf_rdN ..,trivial,trivial,RejectionAdmission.room_lf ..,⟨trivial,lc⟩,trivial⟩,?_⟩
  simp only [program,core,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
  exact ⟨cf_rdN ..,cf_rdN ..,trivial,trivial,RejectionAdmission.room_cf ..,⟨trivial,cc⟩,rfl⟩

open Classical in
theorem law (p : AEAD.Params) (priv : Bool) (T : ℕ) (us : List W) (q : W)
    (hl : q.length≤T) (ht : us.length≤T) (hn : ∀ w ∈ us,w.length=p.nonceLen) :
    (machine p priv T).run (encodeTuple [encodeTuple us,q]) =
      PMF.pure (if us.length<T ∧ allowed p priv q us then [true] else []) := by
  have hs : (encodeTuple us).length≤capacity p T := (storage _ _ hn).le.trans (Nat.mul_le_mul_right _ ht)
  rw [machine,Kit.run_machineC (.prog (program p priv T)) (wf_of_lf _ (shapes_prog p priv T).1) 0 4 le_rfl _
    (by simp [encodeTuple_cons,encodeTuple_nil,inputCap,length_frame]; omega),
    Kit.law_eq_run_flat_of_coinFree (.prog (program p priv T)) (shapes_prog p priv T).2,PMF.pure_map]
  apply congrArg PMF.pure
  change (program p priv T).run _ 4 = _
  simp only [program,run_seq]
  rw [run_rdN (o:=2) (x:=0) (d:=5) (by decide) (by decide) (by decide) (encodeTuple us) (encodeTuple [q]) _ _
    (by simp [inputStore,encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_rdN (o:=1) (x:=0) (d:=5) (by decide) (by decide) (by decide) q [] _ _
    (by simp [encodeTuple_cons,encodeTuple_nil]) (by simp [inputStore]) (by omega)]
  apply core_run <;> simp_all [run_prim,Prim.apply,inputStore]

end Foundations.NonceRouteMachine
