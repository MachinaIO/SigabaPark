import Definitions.Def_Foundations_SigmaOrSessionAccess
import Definitions.Def_Foundations_IDHostFields

/-! Count variable-width tagged prover sessions. Each complete frame, including
a spent slot's empty frame, advances the unary handle by one. -/
namespace Foundations.SigmaOrRawCount
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GGMHM GlueP ElGamalM ShamirRoot
abbrev W := List Bool
def code (N : ℕ) : ℕ → Prog 42
  | 0 => .nop 41
  | k+1 => .ifBlank 0 (.nop 41) (rdN 8 0 39 (N+1) ⨾ .prim (.clear 8) ⨾ .prim (.snoc 41 true) ⨾ code N k)
theorem shape (N : ℕ) : ∀ k,(code N k).LoopFree ∧ (code N k).CoinFree
  | 0 => ⟨trivial,rfl⟩
  | k+1 => by
    have ⟨a,b⟩ := shape N k
    refine ⟨⟨trivial,lf_rdN ..,trivial,trivial,a⟩,?_⟩
    have c := cf_rdN (8:Fin 42) 0 39 (N+1)
    simp only [CoinFree] at *
    simp [code,Prog.nop,coinFreeB,c,b]
theorem count (N : ℕ) : ∀ k,(code N k).pcount≤1+k*(10*(N+1)+10)
  | 0 => by simp [code,Prog.nop,pcount]
  | k+1 => by have ih := count N k;simp only [code,Prog.nop,pcount,pcount_rdN];ring_nf at ih ⊢;omega
theorem evaluate (N : ℕ) : ∀ k (l : List W) (s : Store 42), s 0=encodeTuple l → s 39=[] →
    (∀ w∈l,w.length≤N) → run (code N k) s 41=s 41++unary (min k l.length)
  | 0,l,s,h,z,wide => by simp [code,run_nop,unary]
  | k+1,[],s,h,z,wide => by simp [code,run_ifBlank,h,encodeTuple_nil,run_nop,unary]
  | k+1,w::l,s,h,z,wide => by
    rw [encodeTuple_cons] at h
    have nonempty : s 0≠[] := by rw [h];simp [Turing.MultiTapeTM.frame]
    rw [code,run_ifBlank,if_neg nonempty,run_seq,run_rdN (by decide) (by decide) (by decide) w (encodeTuple l) _ _ h z
      (Nat.lt_succ_of_le (wide w (by simp))),run_seq,run_prim,run_seq,run_prim]
    rw [evaluate N k l _ (by simp [Prim.apply]) (by simp [Prim.apply,z]) (fun x hx => wide x (by simp [hx]))]
    simp [Prim.apply,unary,Nat.succ_min_succ,List.replicate_succ,List.append_assoc]
noncomputable def stage (N T : ℕ) : Stage := ⟨pM (code N T) N,_,cost_pM_le _ (shape ..).1 _⟩
theorem law (N T : ℕ) (l : List W) (fit : (encodeTuple l).length≤N) :
    (stage N T).M.run (encodeTuple l)=PMF.pure (unary (min T l.length)) := by
  rw [stage,run_pM_law _ (shape ..).1 _ _ fit,law_eq_run_of_coinFree _ (shape ..).2,PMF.pure_map]
  simpa [inputStore] using congrArg PMF.pure (evaluate N T l (inputStore 0 (encodeTuple l)) rfl rfl
    (fun w hw => (Cascade.PacketRoute.field_len _ _ hw).trans fit))
theorem uniform : ∃ K d : ℕ,∀ N T,(stage N T).M.cost≤K*(N+T+1)^d := by
  refine ⟨KM*32^2,4,?_⟩
  intro N T
  apply (stage N T).cost.trans
  have hc := count N T
  change KM*(N+(code N T).pcount+1)^2≤_
  calc
    _ ≤ KM*(32*(N+T+1)^2)^2 := by gcongr <;> nlinarith
    _ = _ := by ring
end Foundations.SigmaOrRawCount
