import Definitions.Def_Foundations_ChapterThirteenNativeSequence
import Definitions.Def_Foundations_FDHRuntimeWires
import Definitions.Def_Foundations_ROMKDFInputTape
import Definitions.Def_Foundations_ROMKDFCacheEncoding

/-! # Dynamic private-root lookup and fresh sampling on runtime FDH challenges
A private fresh uniform root accompanies each call. An explicit bounded
scan checks the actual associative cache before the public image is formed.
On an existing coordinate the unused random draw costs no statistical loss. -/
namespace Foundations.FDHRuntimeLookup
open SigabaNeo Cslib ROM ROMKDF IDHostCircuit FDHRuntimeWires
open SigabaNeo.Tape.Prog Cascade.RedLookup GGM GGMHM
def store (src y tag data cache : Word) := encodeTuple [src,y,tag,data,cache]
noncomputable def prep := tupleW [tupleW [field 0,(field 1).atField 4],raw]
noncomputable def machine (h : ROM.Params) (N B : ℕ) :=
  let R := InputTape.machine B h.outLen
  let F := prep.gate R.time
  (R.andThenLin F.M).andThenLin (Carry.onFirst (lookupM (CacheEncoding.entryCap h) N F.bound) F.bound)

set_option maxRecDepth 6000 in
theorem run (h : ROM.Params) (N B : ℕ) (q src y tag data : Word) (s : State)
    (fit : (encodeTuple [q,store src y tag data (CacheEncoding.cache s)]).length≤B)
    (size : s.table.length≤N)
    (entries : ∀ e∈CacheEncoding.entries s,EntOK (CacheEncoding.entryCap h) e) :
    let es := store src y tag data (CacheEncoding.cache s)
    (machine h N B).run (encodeTuple [q,es]) =
      (uniformWord h.outLen).map (fun v => encodeTuple
        [resultWord ((s.table.lookup q).map (fun z => (false,z))),encodeTuple [q,es,v]]) := by
  intro es
  let R := InputTape.machine B h.outLen
  let F := prep.gate R.time
  have drawn : R.run (encodeTuple [q,es])=(uniformWord h.outLen).map (fun v => encodeTuple [q,es,v]) := by
    rw [InputTape.law_machine]
    apply congrArg (fun g => (uniformWord h.outLen).map g);funext v
    have pre : (encodeTuple [q,es]).length≤B+1 := fit.trans (Nat.le_succ _)
    rw [InputTape.appendChallenge,List.take_of_length_le pre]
    simp only [encodeTuple_cons,encodeTuple_nil,
      List.append_nil,List.append_assoc]
  let z := fun v => encodeTuple [q,es,v]
  let pair := encodeTuple [q,CacheEncoding.cache s]
  have zfit (v : Word) (hv : v∈(uniformWord h.outLen).support) : (z v).length≤R.time := by
    apply ElGamalM.length_le_time_of_mem R (encodeTuple [q,es])
    rw [drawn];exact (PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩
  have value (v : Word) (hv : v∈(uniformWord h.outLen).support) :
      prep.value R.time ⟨z v,zfit v hv⟩=encodeTuple [pair,z v] := by
    simp [prep,tuple_value,field,value_at,raw,IDHostCircuit.root,FDHRuntimeWires.input,z,pair,es,store,nth_tuple,List.getD]
  apply ChapterThirteenNativeSequence.run R F.M (Carry.onFirst (lookupM (CacheEncoding.entryCap h) N F.bound) F.bound)
      _ _ z (fun v => encodeTuple [pair,z v]) _ drawn
  · intro v hv
    exact (prep.run R.time ⟨z v,zfit v hv⟩).trans (congrArg PMF.pure (value v hv))
  · intro v hv
    have cap := prep.fits R.time ⟨z v,zfit v hv⟩
    rw [value v hv] at cap
    have cq : pair.length≤F.bound := (Cascade.PacketRoute.field_len [pair,z v] pair (List.mem_cons_self ..)).trans cap
    have found := run_lookupM (CacheEncoding.entryCap h) N F.bound (CacheEncoding.entries s) q
      (by simpa [CacheEncoding.entries] using size) entries cq
    have hit : (lookupM (CacheEncoding.entryCap h) N F.bound).run pair=PMF.pure (resultWord (lookV (CacheEncoding.entries s) q)) := found
    rw [Carry.run_onFirst_of _ F.bound pair (encodeTuple [z v]) (encodeTuple_cons ..) cap,
      hit,PMF.pure_map,CacheEncoding.query];rfl

end Foundations.FDHRuntimeLookup
