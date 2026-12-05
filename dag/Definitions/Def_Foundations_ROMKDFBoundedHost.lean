import Definitions.Def_Foundations_ROMKDFLogPort
import Definitions.Def_Foundations_Impl_GGM_RedOracle

/-! # Bounded cache and transcript for the KDF recorder
The service saturates after one more public call than the original adversary can make.
It then has an invariant on every state needed for inlining. The saturation branch has
zero probability in the original experiment. The terminal port leaves the state intact. -/
namespace Foundations.ROMKDF.BoundedHost
open Cslib SigabaNeo ROM

def Good (h : ROM.Params) (N L : ℕ) (s : ROM.State) :=
  s.publicLog.length ≤ N ∧ (∀ w ∈ s.publicLog,w.length ≤ L) ∧
  s.table.length ≤ s.publicLog.length ∧
  ∀ e ∈ s.table, e.1.length ≤ h.maxInput ∧ e.2.length = h.outLen

noncomputable def hash (h : ROM.Params) (N : ℕ) (w : Word) (s : ROM.State) :=
  if s.publicLog.length < N then ROM.hash h true w s else PMF.pure ([],s)

noncomputable def host (h : ROM.Params) (N T : ℕ) (q : Fin 2 × Word) (s : ROM.State) :=
  if q.1=0 then hash h N q.2 s else PMF.pure ((encodeTuple s.publicLog).take (LogPort.cap T),s)

theorem initial (h : ROM.Params) (N L : ℕ) : Good h N L empty := by simp [Good,empty]

theorem step (h : ROM.Params) (N L : ℕ) (w : Word) (s : ROM.State) (hw : w.length ≤ L)
    (hs : Good h N L s) (r : Word × ROM.State) (hr : r ∈ (hash h N w s).support) :
    Good h N L r.2 ∧ r.1.length ≤ h.outLen := by
  rcases hs with ⟨hc,hl,ht,he⟩
  unfold hash at hr
  split at hr
  next active =>
    have logged := hash_logged h w s r hr
    have counts : r.2.publicLog.length ≤ N := by simp [logged]; omega
    have lens : ∀ u ∈ r.2.publicLog, u.length ≤ L := by simpa [logged] using And.intro hw hl
    refine ⟨⟨counts,lens,?_,?_⟩,?_⟩
    all_goals
      by_cases valid : w.length ≤ h.maxInput
      · cases hit : s.table.lookup w with
        | none =>
          rw [hash_fresh _ _ _ _ valid hit] at hr
          obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          have size := BitString.length_of_mem_support_uniformList ha
          first | exact size.le | simp [program,record] <;> omega | simpa [program,record] using And.intro (And.intro valid size) he
        | some v =>
          rw [hash_hit _ _ _ _ _ valid hit,PMF.mem_support_pure_iff] at hr
          subst r
          first | exact he | simpa [record] using ht.trans (Nat.le_succ _) |
            (obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
             exact (he (w,v) (eq ▸ List.mem_append_right _ (List.mem_cons_self ..))).2.le)
      · simp [ROM.hash,valid,PMF.mem_support_pure_iff] at hr
        subst r
        first | exact he | exact Nat.zero_le _ | simpa [record] using ht.trans (Nat.le_succ _)
  next full =>
    rw [PMF.mem_support_pure_iff] at hr
    subst r; exact ⟨⟨hc,hl,ht,he⟩,Nat.zero_le _⟩

theorem hash_law (h : ROM.Params) (A : Machine 1) (u : Word) :
    A.runWith (fun q => hash h (A.time+1) q.2) u empty =
    A.runWith (fun q => ROM.hash h true q.2) u empty := by
  let N := A.time+1
  let O := fun q : Fin 1 × Word => hash h N q.2
  let J := fun q : Fin 1 × Word => ROM.hash h true q.2
  let G := fun s : ROM.State => s.publicLog.length < N
  have grow (q : Fin 1 × Word) (s : ROM.State) (r : Word × ROM.State) (hr : r ∈ (J q s).support) :
      r.2.publicLog.length = s.publicLog.length + 1 := by simp [hash_logged h q.2 s r hr]
  have same := PRFMAC.runWith_agree O J G
    (by intro q s full r hr; rw [show O q s=PMF.pure ([],s) from if_neg full,PMF.mem_support_pure_iff] at hr; exact hr ▸ full)
    (by intro q s full r hr; change ¬r.2.publicLog.length<N; dsimp [G] at full; rw [grow q s r hr]; omega)
    (fun q s active _ _ => by rw [show O q s=J q s from if_pos active])
    (A.machine.runOracle A.time u) empty
  have bound (F : Fin 1 × Word → StateT ROM.State PMF Word)
      (hg : ∀ q s r, r ∈ (F q s).support → r.2.publicLog.length ≤ s.publicLog.length+1)
      (r : Word × ROM.State) (hr : r ∈ (A.runWith F u empty).support) : G r.2 := by
    have b := (GGM.final_mono F (fun s => s.publicLog.length) (fun _ => True)
      (fun q s _ z hz => ⟨trivial,hg q s z hz⟩) A u empty trivial r hr).2
    exact Nat.lt_succ_of_le (by simpa [empty] using b)
  have hO := bound O (by
    intro q s r hr; unfold O hash at hr; split at hr
    · exact (grow q s r hr).le
    · rw [PMF.mem_support_pure_iff] at hr; subst r; simp)
  have hJ := bound J (fun q s r hr => (grow q s r hr).le)
  change A.runWith O u empty = A.runWith J u empty
  ext r
  by_cases ok : G r.2
  · exact same r ok
  · rw [(PMF.apply_eq_zero_iff ..).mpr (fun hr => ok (hO r hr)),
      (PMF.apply_eq_zero_iff ..).mpr (fun hr => ok (hJ r hr))]

theorem output (h : ROM.Params) (A : Machine 1) (u : Word) :
    ((LogPort.machine A).runWith (host h (A.time+1) A.time) u empty).map Prod.fst =
      (A.runWith (fun q => ROM.hash h true q.2) u empty).map (fun z => encodeTuple z.2.publicLog) := by
  let J := host h (A.time+1) A.time
  have h0 : (fun q : Fin 1 × Word => J (q.1.castSucc,q.2)) = fun q => hash h (A.time+1) q.2 := by
    funext q; rcases q with ⟨o,w⟩; obtain rfl : o=0 := Subsingleton.elim ..; rfl
  have last (w : Word) (s : ROM.State) : J (Fin.last 1,w) s =
      PMF.pure ((encodeTuple s.publicLog).take (LogPort.cap A.time),s) := rfl
  rw [LogPort.machine,OutQ.runWith_outQuery _ _ J _ _ (by rw [h0]; exact ThresholdOracleClock.halts A _ u empty)
    (by intro w s r hr; rw [last,PMF.mem_support_pure_iff] at hr; subst r; exact List.length_take_le ..),
    h0,ThresholdOracleClock.law,hash_law,PMF.map_bind,PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [last,PMF.pure_map,List.take_of_length_le (LogPort.log_word_bound h A u r hr)]
  rfl

end Foundations.ROMKDF.BoundedHost
