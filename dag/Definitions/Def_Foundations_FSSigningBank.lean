import Definitions.Def_Foundations_FSSimPacket
import Definitions.Def_Foundations_ConversationPublicStart

/-! # Physical signing bank for a clocked Fiat–Shamir ROM forger
A re-entrant native loop draws one simulated conversation per guest transition.
It passes the whole ordered bank, public key and saved seed to the continuation.
The proof compares the decoded bank to the distribution consumed by both forks. -/
namespace Foundations.FSSigningBank
open SigabaNeo Cslib ROM SigmaProtocol FSSignatureReplay RevocationTree.Batch
open Probability Probability.PMF FSSimPacket
noncomputable def boot (M D : Machine) (F t : ℕ) := ConversationQueue.machine M M D F 0 t
def packet (key seed : Word) (ws : List Word) := encodeTuple ([key,seed]++ws)
theorem ordered (M D : Machine) (F t : ℕ) (key seed : Word) (hm : M.time≤F) (hk : key.length≤F) (hs : seed.length≤F) :
    (boot M D F t).run (encodeTuple [key,seed]) =
    (iid (M.run key) t).bind (fun v => D.run (packet key seed (List.ofFn v))) := by
  rw [boot,ConversationQueue.law _ _ _ _ _ _ _ _ hm hm hk hs]
  simp only [TranscriptHybrid.draws,List.append_nil,ConversationPublicStart.tuples];rfl

noncomputable def cap (M : Machine) (n : ℕ) := M.time+4*n+2
noncomputable def bankM (M : Machine) (n t : ℕ) := boot M (GGMHM.idM ((t+2)*(2*cap M n+1))) (cap M n) t
noncomputable def decode (p : SigmaProtocol.Params) (t : ℕ) (raw : Word) := ((decodeTuple (t+2) raw).drop 2).map (read p)

theorem decoded {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (A : Machine 2)
    (n : ℕ) (hw : (SigmaProtocol.paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hl : p.chalLen≤n) (seed : Word)
    (hs : seed.length≤n) :
    let M := sampler (I.machine Alg.simulate) n p.chalLen
    let key := encodeTuple [SigmaProtocol.paramsWord R p,R.encY y]
    ((bankM M n A.time).run (encodeTuple [key,seed])).map (decode p A.time)=
      FSClockedReplay.bank p A (FSForgeExtraction.simSource p I y) := by
  intro M key
  have hk : key.length≤cap M n := by simp [key,cap,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil];omega
  rw [bankM,ordered _ _ _ _ _ _ (by unfold cap;omega) hk (by unfold cap;omega),PMF.map_bind,
    FSClockedReplay.bank,←law p I y n hw hy hl,iid_map,PMF.map_comp]
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  have lengths : ∀ i,(v i).length≤M.time := by
    intro i;apply MLoop.length_le_time_of_mem_run M key
    exact (mem_support_iid_iff _ _ |>.mp hv) i
  have hfit := Glue.length_encodeTuple_le ([key,seed]++List.ofFn v) (cap M n) (by
    intro w h
    rcases List.mem_append.mp h with start|entry
    · rcases List.mem_cons.mp start with rfl|last
      · exact hk
      · obtain rfl : w=seed := List.mem_singleton.mp last
        unfold cap;omega
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp entry
      have L := lengths j
      unfold cap;omega)
  have size : ([key,seed]++List.ofFn v).length=A.time+2 := by simp
  rw [size] at hfit
  rw [packet,GGMHM.run_idM _ _ hfit,PMF.pure_map]
  have e := decodeTuple_encodeTuple ([key,seed]++List.ofFn v)
  rw [size] at e
  change PMF.pure (((decodeTuple (A.time+2) (encodeTuple ([key,seed]++List.ofFn v))).drop 2).map (read p)) = _
  rw [e]
  simp [List.map_ofFn,Function.comp_def]

theorem uniform : ∃ C d : ℕ,∀ (M D : Machine) (F t : ℕ),(boot M D F t).cost≤C*(F+t+M.cost+M.cost+D.cost+1)^d := by
  obtain ⟨C,d,h⟩ := ConversationQueue.uniform
  exact ⟨C,d,fun M D F t => by simpa [boot] using h M M D F 0 t⟩
end Foundations.FSSigningBank
