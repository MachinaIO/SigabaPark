import Definitions.Def_Foundations_FDHRuntimeLookup

open Foundations FDHRuntimeLookup
open SigabaNeo Cslib ROM ROMKDF IDHostCircuit FDHRuntimeWires
open SigabaNeo.Tape.Prog Cascade.RedLookup GGM GGMHM
open Foundations.FDHRuntimeLookup

/-- The FDH port physically samples a candidate root and reads the real associative cache, retaining the canonical key, image and control state in the same trace. -/
theorem solution (h : ROM.Params) (N B : ℕ) (q src y tag data : Word) (s : State)
    (fit : (encodeTuple [q,store src y tag data (CacheEncoding.cache s)]).length≤B)
    (size : s.table.length≤N)
    (entries : ∀ e∈CacheEncoding.entries s,EntOK (CacheEncoding.entryCap h) e) :
    let es := store src y tag data (CacheEncoding.cache s)
    (FDHRuntimeLookup.machine h N B).run (encodeTuple [q,es]) =
      (uniformWord h.outLen).map (fun v => encodeTuple
        [resultWord ((s.table.lookup q).map (fun z => (false,z))),encodeTuple [q,es,v]]) := by
  exact FDHRuntimeLookup.run h N B q src y tag data s fit size entries
