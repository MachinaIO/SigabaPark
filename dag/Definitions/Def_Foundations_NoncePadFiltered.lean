import Definitions.Def_Foundations_NoncePadJournalDriver
import Definitions.Def_Foundations_NoncePadPairDriver

/-! One pad-only machine samples a hash key once, runs the original forger, rejects
reused signing nonces and tests the terminal candidate against the signed-pair journal. -/
namespace Foundations.NoncePadFiltered
open SigabaNeo SigabaNeo.Tape.Prog Cslib NoncePadJournalJob
open NoncePadJournalRouter (valid route)
abbrev Oracle (σ : Type) := Fin 1 × W → StateT σ PMF W
noncomputable def logical {σ} (tag : Oracle σ) (q : Fin 1 × W) (u : σ) : PMF (W × σ) :=
  match decodeArgs 4 q.2 with
  | some [m,t,v,[b]] => (tag (0,v++m) u).map fun z => (if b then z.1 else [decide (z.1=t)],z.2)
  | _ => PMF.pure ([],u)
theorem command {σ} (tag : Oracle σ) (b : Bool) (m t v : W) (u : σ) :
    logical tag (0,NoncePadDuplexWire.request b m t v) u=
      (tag (0,v++m) u).map fun z => (if b then z.1 else [decide (z.1=t)],z.2) := by
  simp only [logical,NoncePadDuplexWire.request,show decodeArgs 4 (encodeTuple [m,t,v,[b]])=some [m,t,v,[b]]
    from CPACipher.decodeArgs_encodeTuple [m,t,v,[b]]]
noncomputable def caller (m : NonceMAC.Params) (L : ℕ) (A : Machine 1) :=
  NoncePadJournalDriver.machine m (L+1) (NoncePadPairJournal.machine m A)
noncomputable def machine (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :=
  NoncePadDuplexMachine.machine p f h eps H (caller (NonceTagMachine.params p f) f.outLen A)

theorem wire_fit (p : NonceMAC.Params) (L : ℕ) (A : Machine 1) (b : Bool) (q m t v : W)
    (hq : q.length≤(NoncePadPairJournal.machine p A).time) (ok : valid p b q m t v) :
    (NoncePadDuplexWire.request b m t v).length≤(caller p L A).time := by
  let T := (NoncePadPairJournal.machine p A).time
  have lo : T+4≤(caller p L A).time := by
    simp only [caller,NoncePadJournalDriver.machine,InlineFwd.fwdMachine,Machine.time_ofPTMOps,InlineFwd.fwdTime]
    dsimp only [T];omega
  apply le_trans _ lo
  change q.length≤T at hq
  obtain ⟨_,_,ht,rfl⟩ := ok
  cases b <;> (try have et := ht rfl;subst t) <;>
    simp [NoncePadDuplexWire.request,NoncePadJournalRouter.raw,GGM.length_encodeTuple'] at * <;> omega

theorem sampled (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1)
    (pad : Oracle Unit) (x : W) :
    let m := NonceTagMachine.params p f
    let G := logical (CWR.ORf p f h eps H pad)
    (machine p f h eps H A).runWith pad x ()=(uniformWord h).bind fun k =>
      ((NoncePadPairJournal.machine m A).runWith (NoncePadJournalDriver.joint m G) [] ([[]],some k,())).map
        fun z => (z.1,z.2.2.2) := by
  intro m G
  let A' := NoncePadPairJournal.machine m A
  let D := caller m f.outLen A
  let tag := CWR.ORf p f h eps H pad
  let O := NoncePadDuplexMachine.oracle D f.outLen tag
  have ht (q : W) (u) (z) (hz : z∈(tag (0,q) u).support) := (CWR.ORf_state p f h eps H pad (0,q) u z hz).1
  have classify (b : Bool) (q : W) (en : (route m b q).needle≠[]) : ∃ a t v,valid m b q a t v := by
    by_contra no;rw [NoncePadJournalRouter.invalid_route m b q no] at en;exact en rfl
  have same (b : Bool) (q : W) (hq : q.length≤A'.time) (en : (route m b q).needle≠[]) :
      O (0,(route m b q).command)=G (0,(route m b q).command) := by
    obtain ⟨a,t,v,good⟩ := classify b q en
    rw [NoncePadJournalRouter.valid_route _ _ _ _ _ _ good]
    funext u
    exact (NoncePadDuplexMachine.command D f.outLen tag ht b a t v u (wire_fit m _ _ _ _ _ _ _ hq good)).trans
      (command tag b a t v u).symm
  have cap (b : Bool) (q : W) (_ : q.length≤A'.time) (u) (en : (route m b q).needle≠[])
      (z) (hz : z∈(G (0,(route m b q).command) u).support) : z.1.length≤f.outLen+1 := by
    obtain ⟨a,t,v,good⟩ := classify b q en
    rw [NoncePadJournalRouter.valid_route _ _ _ _ _ _ good] at hz
    change z∈(logical tag (0,NoncePadDuplexWire.request b a t v) u).support at hz
    rw [command,PMF.mem_support_map_iff] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    have small := ht _ u y hy
    cases b
    · simp
    · exact small.trans (Nat.le_succ _)
  rw [machine,NoncePadDuplexMachine.sampled]
  apply congrArg (PMF.bind _);funext k
  change (D.runWith O [] (some k,())).map _=_
  rw [show D.runWith O [] (some k,())=_ from NoncePadJournalDriver.run m (f.outLen+1) A' O G same cap [] (some k,()),PMF.map_comp]
  rfl

theorem cost (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (A : Machine 1) :
    let m := NonceTagMachine.params p f
    let L := f.outLen
    let T := (NoncePadPairJournal.machine m A).time
    let D := caller m L A
    let M := NoncePadDuplexWire.pre (NoncePadDuplexMachine.width D L)
    (machine p f h eps H A).cost ≤ NoncePadCompiler.factor p f h eps H*
      (KeyedMachineRelay.overhead M (NoncePadDuplexMachine.check D L).time M.time L*
        (ParallelReplyRelay.factor (NoncePadDuplexWire.post (NoncePadDuplexMachine.cap D L)) D.time L*
          (InlineFwd.fwdFactor0 (NoncePadJournalDriver.family m T (L+1)) (NoncePadJournalDriver.clock m T (L+1))
            (NoncePadJournalDriver.S T (L+1)) (encodeTuple [[]]).length*InlineFwd.wsFactor (encodeTuple [[]]).length*
              (4*(1+(NonceMAC.paramsWord m).length+A.cost+39)^7)))) := by
  intro m L T D M
  apply (NoncePadDuplexMachine.cost p f h eps H D).trans
  gcongr
  apply (NoncePadJournalDriver.cost m (L+1) (NoncePadPairJournal.machine m A)).trans
  gcongr
  exact NoncePadPairDriver.cost m A
end Foundations.NoncePadFiltered
