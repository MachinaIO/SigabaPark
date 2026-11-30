import Definitions.Def_Foundations_Cascade_HistoryExecution
import Definitions.Def_Foundations_Cascade_PacketMachine

/-! # Law of the closed cascade packet machine

The physical prefix gate and history lookup reproduce the capped prefix-free
oracle. Every reachable resumption satisfies the input bounds of its machine
stages, including on host replies shorter than the key width.
-/
namespace Foundations.Cascade.ResumeLaw
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing NMAC PacketChain ShamirRoot
open PacketRoute ResumeRoutes ResumeMachine PrivateState ForwardPacket LazyChildren
open ReachablePacket HistoryExecution NodeExecution
abbrev Word := List Bool

theorem decoded (xs : List Word) : decodeBy PrefixFreePRF.tupleEmb (encodeTuple xs)=some xs := by
  unfold decodeBy
  split
  · rename_i h
    exact congrArg some (PrefixFreePRF.tupleEmb.injective (Classical.choose_spec h))
  · rename_i h;exact False.elim (h ⟨xs,rfl⟩)

theorem canonical {xs : List Word} {q : Word} (hd : decodeBy PrefixFreePRF.tupleEmb q=some xs) :
    q=encodeTuple xs := by
  unfold decodeBy at hd
  split at hd
  · rename_i h;cases hd;exact (Classical.choose_spec h).symm
  · contradiction

noncomputable def outcome (s k n ell s' T : ℕ) (f : Impl PRF.sig) (q a : Word) (c : Context) :=
  (BoundedDispatch.capped T (pfW (cp (prfP s k n) ell s') (NodeDispatch.dispatch s k n ell c.1.1 c.1.2 f (fun _ => a)))
    (0,q) c.2).map fun z => packet T z.1 (c.1,z.2)

theorem lookup_law (s k n ell s' T I N : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (q a : Word) (c : Context) (hg : Good (cp (prfP s k n) ell s') T I c) (ha : a.length=k)
    (bad : Word) (hbad : bad=[] ↔ QueryGate.accepted (cp (prfP s k n) ell s') q c.2.1)
    (hi : (encodeTuple (bad::ws T q a c)).length≤N) :
    (lookupAndRun s k n ell T f N).M.run (encodeTuple (bad::ws T q a c))=outcome s k n ell s' T f q a c := by
  classical
  let p := cp (prfP s k n) ell s'
  apply lookup_run _ _ _ _ _ _ f q a bad c _ hg.2.2.1.1 _ rfl hi
  · intro h
    by_cases hcap : c.2.1.length<T
    · have hno : ¬QueryGate.accepted p q c.2.1 := fun hy => (h.resolve_right (by omega)) (hbad.mpr hy)
      unfold outcome
      rw [BoundedDispatch.capped,if_pos hcap,pfW]
      cases hd : decodeBy PrefixFreePRF.tupleEmb q with
      | none => rw [PMF.pure_map]
      | some xs =>
        have hn : ¬Acc p c.2.1 xs := fun hx => hno ⟨xs,canonical hd,hx⟩
        simp [p] at hn
        simp only [hn,ite_false,PMF.pure_map]
    · simp [outcome,BoundedDispatch.capped,hcap,PMF.pure_map]
  · intro t v hr hb hcap
    obtain ⟨xs,rfl,hacc⟩ := hbad.mp hb
    rw [FreshTable.look] at hr
    cases hf : c.2.1.find? (fun e => decide (e.1=xs)) with
    | none => simp [hf] at hr
    | some e =>
      have he : e.2=v := by simpa [hf] using congrArg (fun z => z.map Prod.snd) hr
      simp [outcome,BoundedDispatch.capped,hcap,pfW,decoded,hacc,hf,PMF.pure_map,he]
  · intro hr hb hcap B hB
    obtain ⟨xs,rfl,hacc⟩ := hbad.mp hb
    rw [FreshTable.look] at hr
    cases hf : c.2.1.find? (fun e => decide (e.1=xs)) with
    | some e => simp [hf] at hr
    | none =>
      simp only [outcome,BoundedDispatch.capped,hcap,ite_true,pfW,decoded,hacc,hf,PMF.map_comp]
      exact fresh_run s k n ell s' T I B f F hc hw xs a c hg ha hacc.2.1.1 hacc.2.1.2 hB

theorem run (s k n ell s' T I N : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (q a : Word) (c : Context) (hg : Good (cp (prfP s k n) ell s') T I c)
    (hq : q.length≤T) (ha : a.length≤k) (hi : (encodeTuple [q,encodeTuple [a,ContextTape.code T c]]).length≤N) :
    (ResumeMachine.stage s k n ell s' T f N).M.run (encodeTuple [q,encodeTuple [a,ContextTape.code T c]]) =
      (PacketKernels.resume s k n ell s' T f q a (ContextTape.code T c)).map
        (fun z => encodeTuple [z.1,ContextTape.persistent T z.2]) := by
  classical
  let p := cp (prfP s k n) ell s'
  let fixedA := PacketKernels.repair k a
  have hfinal : (PacketKernels.resume s k n ell s' T f q a (ContextTape.code T c)).map
      (fun z => encodeTuple [z.1,ContextTape.persistent T z.2])=outcome s k n ell s' T f q fixedA c := by
    rw [PacketKernels.resume,ContextTape.read_code T c,localStep,PMF.map_comp]
    rfl
  rw [hfinal]
  apply pure_chain _ _ _ _ (openPhase_run _ _ _ hi)
  intro h
  apply pure_chain _ _ _ _ (openFixed_run _ _ _ _ _ ha h)
  intro hh
  apply pure_chain _ _ _ _ (openHistory_run _ _ _ _ _ _ _ hh)
  intro hb
  let bad := PrefixTest.flag (¬ QueryGate.accepted p q c.2.1)
  apply pure_carry _ _ _ _ _ bad _ (gateArgs_run _ _ _ _ _ _ _ _ _ hb)
  · intro _
    apply QueryGate.run_machine p _ T q c.2.1 (by omega) hg.2.2.1.1
    intro y hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    have hh := (hg.2.2.1.2 e he).1
    exact (CacheLookup.key_length ⟨hh.1,fun z hz => (hh.2 z hz).le⟩).trans (Nat.le_add_left ..)
  · intro h'
    exact lookup_law s k n ell s' T I _ f F hc hw q fixedA c hg (PacketKernels.repair_length ..) bad
      (by by_cases acc : QueryGate.accepted p q c.2.1 <;> simp [bad,PrefixTest.flag,acc,p] at *) h'

end Foundations.Cascade.ResumeLaw
