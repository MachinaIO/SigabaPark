import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Base
import Definitions.Def_Foundations_Impl_GenericThresholdSig_VerifyLoader

/-! # Public ciphertext validation for threshold AD-only CCA

A ciphertext must encode exactly n canonical frames with at most b payload bits
per frame. The maximum encoded length is n*(2*b+1). All other words reject,
including overlong words with a valid prefix. The tape program reads only the
public ciphertext and uses no secret key.
-/
namespace Foundations.GenericThresholdDecC.VectorGuard
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM
open ElGamalM GlueP GGMHM GenericThresholdSig
def cap (n b : ℕ) := n*(2*b+1)
def check (n b : ℕ) (c : Word) : Bool :=
  decide (c.length ≤ cap n b ∧ c = encodeTuple (ShareTape.parts b n c))

theorem accepts (n b : ℕ) (c : Word) : check n b c = true ↔
    ∃ xs : List Word, xs.length=n ∧ (∀ x ∈ xs, x.length ≤ b) ∧ encodeTuple xs=c := by
  simp only [check,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨_, ShareTape.parts_len b n c, ShareTape.parts_width b n c, h.2.symm⟩
  · rintro ⟨xs,rfl,hw,rfl⟩
    exact ⟨GenericThresholdDec.tuple_bound _ _ _ le_rfl hw, by rw [ShareTape.parts_valid _ _ hw]⟩

theorem honest (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (pk d w : Word) (cs : List Word) (h : cs ∈ (GenericThresholdDec.components p b E pk d w).support) :
    check p.n (PKE.cost E) (encodeTuple cs) = true := by
  obtain ⟨hn,hw⟩ := GenericThresholdDec.Bounds.component_bounds _ _ _ _ _ _ h
  exact (accepts ..).2 ⟨cs,hn,hw,rfl⟩

def inspect (n b : ℕ) : Prog 42 :=
  .prim (.copy 30 0) ⨾ ShareTape.code (cap n b) b n ⨾ .prim (.eq 0 33 41)
def program (n b : ℕ) : Prog 42 :=
  .prim (.copy 19 0) ⨾ dropL 19 (cap n b) ⨾ .ifBlank 19 (inspect n b) (putW 41 [false])
noncomputable def machine (n b : ℕ) := boundedM (program n b) (cap n b)

theorem shape (n b : ℕ) : (program n b).LoopFree ∧ (program n b).CoinFree := by
  obtain ⟨hs1,hs2⟩ := ShareTape.shape (cap n b) b n
  have hd := cf_dropL (19:Fin 42) (cap n b)
  have hf := coinFree_putW (41:Fin 42) [false]
  exact ⟨⟨trivial,lf_dropL ..,⟨trivial,hs1,trivial⟩,loopFree_putW ..⟩,by
    simp only [Prog.CoinFree] at *
    simp [program,inspect,Prog.coinFreeB, *]⟩

theorem inspect_run (n b : ℕ) (c : Word) (hc : c.length ≤ cap n b) :
    run (inspect n b) (inputStore 0 c) 41 = [check n b c] := by
  let s := inputStore (0 : Fin 42) c
  have e : Function.update s 30 (s 0) = ShareTape.state s c [] := by
    funext j; by_cases j=30 <;> by_cases j=33 <;> simp_all [ShareTape.state,s,inputStore,Function.update_apply]
  change run (inspect n b) s 41 = _
  rw [inspect,run_seq,run_prim,run_seq]
  change (Prim.eq 0 33 41).apply (run _ (Function.update s 30 (s 0))) 41 = _
  rw [e,ShareTape.code_run _ _ _ _ _ _ hc (by simp [s,inputStore]) (by simp [s,inputStore]) (by simp [s,inputStore])]
  simp [Prim.apply,ShareTape.state,s,inputStore,check,hc]

theorem machine_run (n b : ℕ) (c : Word) :
    (machine n b).run c = PMF.pure [check n b c] := by
  let N := cap n b
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,program,run_seq,run_prim,run_seq,run_dropL,run_ifBlank]
  by_cases hc : c.length ≤ cap n b
  · rw [List.take_of_length_le (by omega)]
    have he : Function.update (Function.update (inputStore (0:Fin 42) c) 19 ((inputStore (0:Fin 42) c) 0)) 19
        ((((Function.update (inputStore (0:Fin 42) c) 19 ((inputStore (0:Fin 42) c) 0)) 19)).drop (cap n b)) = inputStore 0 c := by
      funext i; by_cases i=19 <;> simp_all [Function.update_apply,inputStore,List.drop_eq_nil_iff.mpr hc]
    simp only [Prim.apply,he]
    rw [if_pos (by simp [inputStore]),inspect_run _ _ _ hc]
  · rw [if_neg (by simp [Prim.apply,inputStore,List.drop_eq_nil_iff]; omega)]
    simp [run_putW,check,hc]

theorem machine_cost (n b : ℕ) : (machine n b).cost ≤
    (KM+6*3^42*65*241)*(100*(n+1)*(cap n b+b+1))^2 := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := ShareTape.count_code (cap n b) b n
  simp [program,inspect,pcount,pcount_dropL,pcount_putW]
  nlinarith
end Foundations.GenericThresholdDecC.VectorGuard
