import Definitions.Def_Foundations_Cascade_ResumeMachine

/-! # Single closed machine for both forwarding phases

A persistent state is empty or contains four frames. A resumption has two
frames. The selector distinguishes these shapes and supplies the original
input to each branch.
-/
namespace Foundations.Cascade.PacketMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open ShamirRoot PacketChain Yao.PrepWriter PacketRoute GlueP GGMHM NMAC
abbrev Word := List Bool

def selector (N : ℕ) : Prog 42 :=
  .ifBlank 12 (Prog.nop 12) (.prim (.copy 13 12) ⨾ rdL 13 8 (N+1) [14,15] ⨾
    .ifBlank 13 (.prim (.snoc 20 true)) (Prog.nop 13))

def argsW (N : ℕ) : Writer :=
  let x := tuple [field N 10,field N 12]
  tuple [x,x,field N 20]

def prog (N : ℕ) := selector N ⨾ (argsW (N+1)).code 0

theorem shape (N : ℕ) : (prog N).LoopFree ∧ (prog N).CoinFree := by
  refine ⟨⟨⟨trivial,trivial,lf_rdL ..,trivial,trivial⟩,(argsW _).lf _⟩,?_⟩
  have a := cf_rdL (13 : Fin 42) 8 (N+1) [14,15]
  have b := (argsW (N+1)).cf 0
  simp_all [prog,selector,Prog.nop,CoinFree,coinFreeB]

noncomputable def mode (N : ℕ) : Stage :=
  ⟨parseM [10,12] (prog N) (N+1) N,_,cost_parseM_le _ (shape _).1 _ _⟩

private theorem formatted (N : ℕ) (q st flag : Word) (s : Store 42)
    (hq : s 10=q) (hc : s 12=st) (hf : s 20=flag) (h40 : s 40=[]) (h41 : s 41=[])
    (hi : (encodeTuple [q,st]).length≤N) (hl : flag.length≤N+1) :
    run ((argsW (N+1)).code 0) s 41 = encodeTuple [encodeTuple [q,st],encodeTuple [q,st],flag] := by
  rw [(argsW _).run_code _ _ h40,Yao.QueryBytes.enc_zero]
  rw [PRFMAC.length_two] at hi
  simp [argsW,value_tuple,field,slice,env,port,put,h40,h41,hq,hc,hf,List.take_of_length_le hl,
    List.take_of_length_le (by omega : q.length≤N+1),List.take_of_length_le (by omega : st.length≤N+1)]

theorem mode_run (N : ℕ) (q st flag : Word)
    (hi : (encodeTuple [q,st]).length≤N)
    (h : (st=[] ∧ flag=[]) ∨ ∃ a b : Word, ∃ rest : List Word,
      st=encodeTuple (a::b::rest) ∧ flag=(if rest=[] then [true] else [])) :
    (mode N).M.run (encodeTuple [q,st])=PMF.pure (encodeTuple [encodeTuple [q,st],encodeTuple [q,st],flag]) := by
  have hh := hi
  rw [PRFMAC.length_two] at hh
  rw [mode,run_parseM _ (by unfold Reserved;decide) _ (shape _).1 (shape _).2 _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro v (rfl|rfl) <;> omega) hi]
  apply congrArg PMF.pure
  let s := ld ([10,12] : List (Fin 42)) [q,st]
  change run (prog N) s 41=_
  rw [prog,run_seq,selector,run_ifBlank]
  rcases h with ⟨rfl,rfl⟩|⟨a,b,rest,rfl,rfl⟩
  · rw [if_pos (show s 12=[] from rfl),run_nop]
    exact formatted _ _ _ _ s rfl rfl rfl rfl rfl hi (by simp)
  · have hs : s 12≠[] := by change encodeTuple (a::b::rest) ≠ encodeTuple [];simp [encodeTuple_injective.eq_iff]
    have hlen : ∀ v ∈ [a,b],v.length<N+1 := by
      intro v hv
      have hm : v∈a::b::rest := by simp at hv;rcases hv with rfl|rfl <;> simp
      have := field_len _ v hm
      omega
    rw [if_neg hs,run_seq,run_prim,run_seq,run_rdL (by decide) (N+1) [14,15] [a,b] (encodeTuple rest) _
      rfl (by decide) (by decide) hlen (by
        change encodeTuple (a::b::rest) = encodeTuple [a,b] ++ encodeTuple rest
        simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]) rfl,run_ifBlank]
    cases rest with
    | nil =>
      rw [if_pos (by rfl),run_prim]
      exact formatted _ _ _ _ _ rfl rfl rfl rfl rfl hi (by simp)
    | cons c cs =>
      rw [if_neg (by change encodeTuple (c::cs)≠encodeTuple [];simp [encodeTuple_injective.eq_iff]),run_nop]
      exact formatted _ _ _ _ _ rfl rfl rfl rfl rfl hi (by simp)

noncomputable def pre (x : PublicPacketCost.Args) := PublicPacketCost.pre x
noncomputable def post (x : PublicPacketCost.Args) (N : ℕ) :=
  ResumeMachine.stage x.s x.k x.n x.ell x.s' x.A.time x.f N

def capacity (x : PublicPacketCost.Args) :=
  4*(x.A.time+x.k+PublicPacketCost.E x+3)

noncomputable def stage (x : PublicPacketCost.Args) :=
  chain (mode (capacity x)) (fun N => PacketBranch.stage N (pre x) (post x N))

theorem prepare (x : PublicPacketCost.Args) (q : Word) (st : PrivateState.Private)
    (hq : q.length≤x.A.time)
    (hg : ReachablePacket.Inv (PublicPacketCost.params x) x.A.time (PublicPacketCost.I x) st) :
    (stage x).M.run (encodeTuple [q,ContextTape.persistent x.A.time st]) =
      (PacketKernels.prep x.ell x.t1 (PublicPacketCost.bits x) x.n x.A.time q st).map
        (fun z => encodeTuple [ComparePhase.request z.1 x.k,z.2]) := by
  have he := ReachablePacket.length_inv hg
  have hi : (encodeTuple [q,ContextTape.persistent x.A.time st]).length≤capacity x := by
    rw [PRFMAC.length_two]
    change (ContextTape.persistent x.A.time st).length≤PublicPacketCost.E x at he
    unfold capacity;omega
  have hh := mode_run _ q _ [] hi (by
    cases st with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some ctx => exact Or.inr ⟨_,_,[_,_],rfl,rfl⟩)
  apply pure_chain _ _ _ _ hh
  intro hb
  rw [PacketBranch.run_stage _ _ _ _ _ _ hb,if_pos rfl]
  exact PacketKernels.prepared (PublicPacketCost.params x) x.A.time x.t1 _ q st hq hg

theorem finish (x : PublicPacketCost.Args) (q a mid : Word) (hq : q.length≤x.A.time)
    (ha : a.length≤x.k) (hm : mid.length≤PublicPacketCost.E x) :
    (stage x).M.run (encodeTuple [q,encodeTuple [a,mid]]) =
      (post x (mode (capacity x)).bound).M.run (encodeTuple [q,encodeTuple [a,mid]]) := by
  have hi : (encodeTuple [q,encodeTuple [a,mid]]).length≤capacity x := by
    rw [PRFMAC.length_two,PRFMAC.length_two]
    unfold capacity;omega
  have hh := mode_run _ q _ [true] hi (Or.inr ⟨a,mid,[],rfl,rfl⟩)
  apply pure_chain _ _ _ _ hh
  intro hb
  rw [PacketBranch.run_stage _ _ _ _ _ _ hb,if_neg (by decide)]

end Foundations.Cascade.PacketMachine
