import Definitions.Def_Foundations_FSPrefixSpace
import Definitions.Def_Foundations_ROMHashImpl
import Definitions.Def_Foundations_ElGamal_FwdKit

/-! # Fixed bounds for the soundness prover's second phase
Every candidate supported after a saved fresh query also occurs in the
original experiment. Parsing bounds its response and commitment by the native
clock. The saved challenge, the verifier lookup and the validity flag have
public bounds even for malformed output and overlength verifier queries. -/
namespace Foundations.FSSessionBounds
open SigabaNeo Cslib ROM SigmaProtocol FSHistorySound FSSavedRun FiatShamirROMSound
open SigabaNeo.Tape.Prog Turing ROMHashImpl

theorem resumed (h : ROM.Params) (A : Machine 1) (x : Word) (j : ℕ) (q : Port) (s : ROM.State)
    (k : Word → Split.Prog Port Word Candidate)
    (prefixMem : Sum.inr (q,s,k) ∈ (pause (O h) (client A x) empty j).support)
    (freshHit : fresh h q s=true) (c : Word) (hc : c ∈ (uniformWord h.outLen).support)
    (r : Candidate × ROM.State) (mem : r ∈ (ProbOracleComp.runWith (O h) (k c) (install q s c)).support) :
    r ∈ (execution h A x).support := by
  let obs : FSOneSession.Saved × Option Word × (Candidate × ROM.State) := (.inr (q,s,k),some c,r)
  have existsObs : obs ∈ ((pause (O h) (client A x) empty j).bind (after (O h))).support := by
    apply (PMF.mem_support_bind_iff ..).mpr ⟨_,prefixMem,?_⟩
    rw [after,draw h q s freshHit,PMF.bind_map]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨c,hc,(PMF.mem_support_map_iff ..).mpr ⟨r,mem,rfl⟩⟩
  rw [← factor] at existsObs
  obtain ⟨hist,hh,eq⟩ := (PMF.mem_support_map_iff ..).mp existsObs
  have last := congrArg (fun o : FSOneSession.Saved × Option Word × (Candidate × ROM.State) => o.2.2) eq
  have out : hist.1=r := by
    simp only [observe] at last
    split at last <;> exact last
  rw [show execution h A x=(walk (O h) (client A x) empty).map Prod.fst from (erase ..).symm]
  exact (PMF.mem_support_map_iff ..).mpr ⟨hist,hh,out⟩

private theorem size_step (h : ROM.Params) (q : Port) (s : ROM.State) (good : Sized h s)
    (r : Word × ROM.State) (mem : r ∈ (O h q s).support) : r.1.length≤h.outLen ∧ Sized h r.2 := by
  by_cases ok : q.2.length≤h.maxInput
  · obtain ⟨len,well⟩ := reply_size h true q.2 s ok good r mem
    exact ⟨len.le,well⟩
  · simp [O,ROM.hash,ok] at mem
    subst r;exact ⟨Nat.zero_le _,good⟩

private theorem parsed (a y t z : Word) (hit : candidate a=some (y,t,z)) :
    y.length≤a.length ∧ t.length≤a.length ∧ z.length≤a.length := by
  unfold candidate at hit
  cases e : decodeArgs 2 a with
  | none => simp [e] at hit
  | some xs =>
    rcases xs with _ | ⟨yw,_ | ⟨π,_ | ⟨v,l⟩⟩⟩ <;> simp [e] at hit
    cases e' : decodeArgs 2 π with
    | none => simp [e'] at hit
    | some ys =>
      rcases ys with _ | ⟨tw,_ | ⟨zw,_ | ⟨v,l⟩⟩⟩ <;> simp [e'] at hit
      obtain ⟨rfl,rfl,rfl⟩ := hit
      have e1 := ElGamalFK.decodeArgs_eq_some e
      have e2 := ElGamalFK.decodeArgs_eq_some e'
      have h1 := congrArg List.length e1;have h2 := congrArg List.length e2
      simp [encodeTuple_cons,encodeTuple_nil] at h1 h2; omega

def room (h : ROM.Params) (A : Machine 1) := h.maxInput+h.outLen+A.time+1

theorem fields (h : ROM.Params) (A : Machine 1) (x q c : Word) (hq : q.length≤h.maxInput) (hc : c.length≤h.outLen)
    (r : Candidate × ROM.State) (mem : r ∈ (execution h A x).support) :
    ∀ w ∈ FSSessionReplyTape.fields q c r.1, w.length ≤ room h A := by
  simp only [execution,client,ProbOracleComp.runWith_bind,PMF.mem_support_bind_iff] at mem
  obtain ⟨a,ha,hrest⟩ := mem
  have hs : Sized h a.2 := by
    apply ProbOracleComp.runWith_invariant (O h) (Sized h) _ _ empty (sized_empty _) a.1 a.2 ha
    intro q s hs y s' hr; exact (size_step h q s hs (y,s') hr).2
  have len := MultiTapePTM.length_output_runOracle_le A.machine (O h) A.time x a.1 empty a.2 ha
  split at hrest
  · rw [ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff] at hrest
    subst r
    intro w hw
    simp [FSSessionReplyTape.fields] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [room] <;> omega
  · rename_i y t z eq
    rw [ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,PMF.mem_support_map_iff] at hrest
    obtain ⟨d,hd,rfl⟩ := hrest
    obtain ⟨hy,ht,hz⟩ := parsed a.1 y t z eq
    have lim := (size_step h _ a.2 hs d hd).1
    intro w hw
    simp [FSSessionReplyTape.fields] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [room] <;> omega

end Foundations.FSSessionBounds
