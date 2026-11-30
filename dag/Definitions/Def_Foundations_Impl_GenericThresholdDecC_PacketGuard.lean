import Definitions.Def_Foundations_Impl_GenericThresholdDecC_VectorGuard

/-! # Guarding the complete server packet before forwarding a secret key

Oversized or malformed ciphertexts route to a fixed public dummy packet.
A successful check forwards the complete original server input with a validity bit.
-/
namespace Foundations.GenericThresholdDecC.PacketGuard
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM
open ElGamalM GlueP GGMHM GenericThresholdSig
def ins : List (Fin 42) := [1,2,3,4]
def bad : Prog 42 := putW 41 (frame [])
def yes (N : ℕ) : Prog 42 := frmN 41 38 N ⨾ .prim (.snoc 41 true)
def good (N n b : ℕ) : Prog 42 :=
  .prim (.copy 38 0) ⨾ rdL 0 39 (N+1) ins ⨾ .prim (.copy 30 3) ⨾
  ShareTape.code N b n ⨾ .prim (.eq 3 33 12) ⨾ .ifBit 12 (yes N) bad
def code (N n b : ℕ) : Prog 42 :=
  .prim (.copy 19 0) ⨾ dropL 19 N ⨾ .ifBlank 19 (good N n b) bad
noncomputable def machine (N n b : ℕ) := boundedM (code N n b) N

theorem shape (N n b : ℕ) : (code N n b).LoopFree ∧ (code N n b).CoinFree := by
  obtain ⟨hl,hf⟩ := ShareTape.shape N b n
  have hd := cf_dropL (19:Fin 42) N
  have hr := cf_rdL (0:Fin 42) 39 (N+1) ins
  have hg := cf_frmN (41:Fin 42) 38 N
  have hx := coinFree_putW (41:Fin 42) [false]
  constructor
  · exact ⟨trivial,lf_dropL ..,⟨trivial,lf_rdL ..,trivial,hl,trivial,⟨lf_frmN ..,trivial⟩,loopFree_putW ..⟩,loopFree_putW ..⟩
  · simp only [Prog.CoinFree] at *
    simp [code,good,bad,yes,Prog.coinFreeB, *]

theorem yes_run (N : ℕ) (s : Store 42) (x : Word) (hs : s 38=x) (hb : s 41=[]) (hx : x.length≤N) :
    run (yes N) s 41 = frame x ++ [true] := by
  rw [yes,run_seq,run_frmN (by decide) N s (by simpa [hs] using hx),run_prim]
  simp [Prim.apply,hs,hb]

theorem good_run (N n b : ℕ) (a sk c d : Word) (hx : (encodeTuple [a,sk,c,d]).length ≤ N) :
    run (good N n b) (inputStore 0 (encodeTuple [a,sk,c,d])) 41 =
    if VectorGuard.check n b c then frame (encodeTuple [a,sk,c,d]) ++ [true] else frame [] := by
  let x := encodeTuple [a,sk,c,d]
  let s := Function.update (ld ins [a,sk,c,d]) (38:Fin 42) x
  have hc := hx
  simp [GGM.length_encodeTuple'] at hc
  have get : run (rdL 0 39 (N+1) ins) (Function.update (inputStore 0 x) 38 x) = s := by
    apply run_rdL_input ins (by unfold ins Reserved; decide) _ [a,sk,c,d] rfl
      (by intro w hw; simp at hw; rcases hw with rfl|rfl|rfl|rfl <;> omega)
    all_goals simp [inputStore,Function.update_apply,ins,x]
    intro j _ _ _ _ hj; simp [hj]
  have eq : Function.update s 30 (s 3) = ShareTape.state s c [] := by
    funext j; by_cases j=30 <;> by_cases j=33 <;> simp_all [ShareTape.state,s,ld,updApp,ins,Function.update_apply]
  have iff' : c = encodeTuple (ShareTape.parts b n c) ↔ VectorGuard.check n b c = true := by
    constructor
    · intro h
      exact (VectorGuard.accepts ..).2 ⟨_,ShareTape.parts_len b n c,ShareTape.parts_width b n c,h.symm⟩
    · simpa [VectorGuard.check] using And.right (a:=c.length ≤ VectorGuard.cap n b) (b:=c=encodeTuple (ShareTape.parts b n c))
  change run (good N n b) (inputStore 0 x) 41 = _
  simp only [good,run_seq,run_prim,Prim.apply]
  simp only [show inputStore (0:Fin 42) x 0 = x from by simp [inputStore],get,eq,ShareTape.code_run N b n s c [] (by omega) (by simp [s,ins,ld,updApp]) (by simp [s,ins,ld,updApp]) (by simp [s,ins,ld,updApp])]
  by_cases h : c = encodeTuple (ShareTape.parts b n c)
  · rw [if_pos (iff'.mp h)]
    rw [run_ifBit,if_pos (by simp only [ShareTape.state,Function.update_self]; simpa [ShareTape.state,s,ins,ld,updApp,hd] using h)]
    apply yes_run N _ _ _ _ hx
    all_goals simp [ShareTape.state,s,ins,ld,updApp,x]
  · rw [if_neg (fun hh => h (iff'.mpr hh))]
    rw [run_ifBit,if_neg (by simpa [ShareTape.state,s,ins,ld,updApp,hd] using h)]
    simp [bad,run_putW]

theorem machine_run (N n b : ℕ) (a sk c d : Word) :
    let x := encodeTuple [a,sk,c,d]
    (machine N n b).run x = PMF.pure
      (if x.length ≤ N ∧ VectorGuard.check n b c = true then frame x ++ [true] else frame []) := by
  intro x
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,code,run_seq,run_prim,run_seq,run_dropL,run_ifBlank]
  by_cases hx : x.length ≤ N
  · rw [List.take_of_length_le (by omega)]
    have he : Function.update (Function.update (inputStore (0:Fin 42) x) 19 ((inputStore (0:Fin 42) x) 0)) 19
        ((((Function.update (inputStore (0:Fin 42) x) 19 ((inputStore (0:Fin 42) x) 0)) 19)).drop N) = inputStore 0 x := by
      funext i; by_cases i=19 <;> simp_all [Function.update_apply,inputStore,List.drop_eq_nil_iff.mpr hx]
    simp only [Prim.apply,he]
    rw [if_pos (by simp [inputStore]),good_run _ _ _ _ _ _ _ hx]
    simp [hx,x]
  · rw [if_neg (by simp [Prim.apply,inputStore,List.drop_eq_nil_iff]; omega)]
    simp [bad,run_putW,hx]

theorem cost (N n b : ℕ) : (machine N n b).cost ≤
    (KM+6*3^42*65*241)*(200*(n+1)*(N+b+1))^2 := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := ShareTape.count_code N b n
  simp [code,good,yes,bad,pcount,pcount_rdL,pcount_frmN,pcount_dropL,pcount_putW,ins]
  nlinarith
end Foundations.GenericThresholdDecC.PacketGuard
