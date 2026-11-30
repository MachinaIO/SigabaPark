import Definitions.Def_Foundations_Cascade_ContextTape
import Definitions.Def_Foundations_Impl_ChaumPedersen_Verify

/-! # Cascade packet request machine

The level counts fixed-width input frames. The request machine skips those
frames and reads at most one block. Its clock bounds malformed inputs too.
The entire context is returned unmodified as the continuation.
-/
namespace Foundations.Cascade.PacketRequest
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP GGMHM ElGamalM DHM NMAC ForwardPacket LazyChildren

def stride (n : ℕ) := 2*n+1
def word (n w : ℕ) (q : Word) := ChaumPedersen.Verify.payload n (q.drop (w*stride n))

def skip (n : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 0
  | m+1 => .ifBlank 11 (Prog.nop 11) (dropL 0 (stride n) ⨾ .prim (.tail 11) ⨾ skip n m)

theorem run_skip (n m w : ℕ) (s : Store 42) (hw : w≤m) (hi : s 11=unary w) :
    run (skip n m) s = Function.update (Function.update s 0 ((s 0).drop (w*stride n))) 11 [] := by
  induction m generalizing w s with
  | zero =>
    obtain rfl : w=0 := by omega
    have hu : Function.update s 11 []=s := by rw [← show s 11=[] from hi,Function.update_eq_self]
    simp [skip,hu]
  | succ m ih =>
    cases w with
    | zero =>
      have hu : Function.update s 11 []=s := by rw [← show s 11=[] from hi,Function.update_eq_self]
      simp [skip,run_ifBlank,hi,unary,hu]
    | succ w =>
      rw [skip,run_ifBlank,if_neg (by simp [hi,unary,List.replicate_succ]),run_seq,run_dropL,
        run_seq,run_prim,ih w _ (by omega) (by simp [Prim.apply,hi,unary,List.replicate_succ])]
      funext j
      by_cases h : j=0 <;> by_cases h' : j=11 <;>
        simp [Function.update_apply,h,h',Prim.apply,List.drop_drop,Nat.succ_mul,Nat.add_comm]

def format (n k N : ℕ) : Prog 42 :=
  unframeN 14 0 n ⨾ frmN 15 14 n ⨾ NumberKit.emitW 15 (unary k) ⨾ frmL 41 N [15,12]

def prog (n k ell N : ℕ) : Prog 42 :=
  .prim (.copy 13 12) ⨾ rdN 11 13 8 (ell+1) ⨾ .prim (.copy 0 10) ⨾ skip n ell ⨾ format n k N

theorem run_format (n k N : ℕ) (s : Store 42) (q mid : Word)
    (hq : s 0=q) (h12 : s 12=mid) (h14 : s 14=[]) (h15 : s 15=[]) (h41 : s 41=[])
    (hN : 2*n+1+k≤N) (hm : mid.length≤N) :
    run (format n k N) s 41 = encodeTuple [ComparePhase.request (ChaumPedersen.Verify.payload n q) k,mid] := by
  let a := ChaumPedersen.Verify.payload n q
  have ha : a.length≤n := ChaumPedersen.Verify.payload_le .. 
  rw [format,run_seq,ChaumPedersen.Verify.parse_raw (by decide : (14 : Fin 42) ≠ 0),run_seq,
    run_frmN (by decide) _ _ (by simpa [hq,h14] using ha),run_seq,NumberKit.run_emitW]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro i (rfl|rfl)
    · simp [h15,h14,hq,unary]; change 2*a.length+1+k≤N;omega
    · simpa [h12] using hm)]
  simp [ComparePhase.request,hq,h12,h14,h15,h41,unary]

theorem run_prog (n k ell N w : ℕ) (q mid tail : Word) (s : Store 42)
    (hw : w≤ell) (hq : s 10=q) (hc : s 12=mid) (hmid : mid=MultiTapeTM.frame (unary w)++tail)
    (h8 : s 8=[]) (h11 : s 11=[]) (h14 : s 14=[]) (h15 : s 15=[]) (h41 : s 41=[])
    (hn : 2*n+1+k≤N) (hm : mid.length≤N) :
    run (prog n k ell N) s 41 = encodeTuple [ComparePhase.request (word n w q) k,mid] := by
  rw [prog,run_seq,run_prim,run_seq,run_rdN (by decide) (by decide) (by decide) (unary w) tail _ _
    (by simp [Prim.apply,hc,hmid]) (by simp [Prim.apply,h8]) (by simp [unary];omega),
    run_seq,run_prim,run_seq,run_skip n ell w _ hw (by simp [Prim.apply,h11])]
  apply run_format <;> simp [Prim.apply,hq,hc,h14,h15,h41,hn,hm]

theorem shapes (n k ell N : ℕ) : (prog n k ell N).LoopFree ∧ (prog n k ell N).CoinFree := by
  have hs (m : ℕ) : (skip n m).LoopFree ∧ (skip n m).CoinFree := by
    induction m with
    | zero => exact ⟨trivial,rfl⟩
    | succ m ih =>
      refine ⟨⟨trivial,lf_dropL ..,trivial,ih.1⟩,?_⟩
      have h := cf_dropL (0 : Fin 42) (stride n)
      have h' := ih.2
      simp_all [skip,Prog.nop,CoinFree,coinFreeB]
  refine ⟨⟨trivial,lf_rdN ..,trivial,(hs ell).1,lf_unframeN ..,lf_frmN ..,lf_emitW ..,lf_frmL ..⟩,?_⟩
  have a := (hs ell).2
  have b := cf_rdN (11 : Fin 42) 13 8 (ell+1)
  have c := cf_unframeN (14 : Fin 42) 0 n
  have d := cf_frmN (15 : Fin 42) 14 n
  have e := NumberKit.coinFree_emitW (15 : Fin 42) (unary k)
  have g := cf_frmL (41 : Fin 42) N [15,12]
  simp_all [prog,format,CoinFree,coinFreeB]

noncomputable def machine (n k ell N : ℕ) := parseM [10,12] (prog n k ell N) (N+1) N

theorem run_machine (n k ell N T : ℕ) (q : Word) (ctx : Context)
    (hw : ctx.1.1≤ell) (hn : 2*n+1+k≤N) (hi : (encodeTuple [q,ContextTape.code T ctx]).length≤N) :
    (machine n k ell N).run (encodeTuple [q,ContextTape.code T ctx]) =
      PMF.pure (encodeTuple [ComparePhase.request (word n ctx.1.1 q) k,ContextTape.code T ctx]) := by
  have h := hi
  rw [PRFMAC.length_two] at h
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shapes ..).1 (shapes ..).2 _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro v (rfl|rfl) <;> omega) hi]
  exact congrArg PMF.pure (run_prog n k ell N ctx.1.1 q _ _ _ hw rfl rfl rfl rfl rfl rfl rfl rfl hn (by omega))

theorem cost_machine (n k ell N : ℕ) : (machine n k ell N).cost ≤ KM*
    (N+2*(8*(N+1)+2)+ell*(2*n+5)+8*(ell+1)+3*n+5*n+k+2*(5*N+2)+16)^2 := by
  have hs (m : ℕ) : pcount (skip n m)≤m*(2*n+5)+1 := by
    induction m with
    | zero => simp [skip,Prog.nop,pcount]
    | succ m ih => simp [skip,pcount,Prog.nop,pcount_dropL,stride,Nat.succ_mul] at *;omega
  apply (cost_parseM_le _ (shapes ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [prog,format,pcount,pcount_rdN,pcount_frmN,pcount_unframeN,pcount_emitW,pcount_frmL,unary]
  have := hs ell
  omega

end Foundations.Cascade.PacketRequest
