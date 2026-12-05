import Definitions.Def_Foundations_OPRFOneMoreFirstCache

/-! # Composition of native probing, allocation, digest update and answer assembly

On a first-cache hit the stored ordinal and group are reused without querying
the DH challenger. On a miss the actual challenge port supplies the group word
and only the native installation tape emits the updated table. The second
cache and the output journal advance together on every fresh proposal. -/
namespace Foundations.OPRFOneMoreCacheExecution
open SigabaNeo Cslib ROM FSCacheTape OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreNativePorts
open OPRFOneMoreCacheTapes OPRFOneMoreFirstCache OPRFOneMoreOutputTape Cascade.RedLookup
variable {G Y : Type} [DecidableEq G]

noncomputable def first (m n : ℕ) (challenge : Word → StateT (Ledger G) PMF Word)
    (x table : Word) (ordinal : ℕ) (s : Ledger G) : PMF (Word × Ledger G) :=
  ((probe m n).run (encodeTuple [x,table])).bind fun z =>
    if z=resultWord none then (challenge [] s).bind fun y =>
      ((given m n).run (encodeTuple [x,table,encodeTuple [unary ordinal,y.1]])).map (·,y.2)
    else PMF.pure (encodeTuple [(decodeTuple 3 z)[2]?.getD [],table],s)

theorem first_hit (C : Codec G Y) (U : PMF G) (power : G → G) (m n : ℕ) (T : ROM.Table)
    (s : Cache Word G Y) (rep : Represents C.group T s) (x : Word) (g : G)
    (hit : s.first.lookup x=some g) (hm : T.length≤m) (hx : x.length≤n) (ht : (wire T).length≤n)
    (ledger : Ledger G) :
    first m n (fun w => oracle C U power (0,w)) x (wire T) s.first.length ledger =
      PMF.pure (encodeTuple [groupEntry C.group ((inputs s).idxOf x) g,wire T],ledger) := by
  rw [first,lookup_ord C.group T s rep x m n hm hx ht,hit,Option.map_some,PMF.pure_bind]
  let entry := groupEntry C.group ((inputs s).idxOf x) g
  have ne : resultWord (some (false,entry)) ≠ resultWord none := by
    intro eq
    have hh := encodeTuple_injective eq
    change [[true],[false],entry]=[[],[],[]] at hh
    simp at hh
  rw [if_neg ne,show decodeTuple 3 (resultWord (some (false,entry)))=[[true],[false],entry] from
    decodeTuple_encodeTuple [[true],[false],entry]]
  rfl

theorem first_miss (C : Codec G Y) (U : PMF G) (power : G → G) (m n : ℕ) (T : ROM.Table)
    (s : Cache Word G Y) (rep : Represents C.group T s) (x : Word) (fresh : s.first.lookup x=none)
    (hm : T.length≤m) (hx : x.length≤n) (hc : ∀ v,(groupEntry C.group s.first.length v).length≤n)
    (ht : (wire T).length≤n) (ledger : Ledger G) :
    first m n (fun w => oracle C U power (0,w)) x (wire T) s.first.length ledger =
      U.map fun v => (encodeTuple [groupEntry C.group s.first.length v,
        wire ((x,groupEntry C.group s.first.length v)::T)],{ledger with challenges:=ledger.challenges++[v]}) := by
  rw [first,lookup_ord C.group T s rep x m n hm hx ht,fresh,Option.map_none,PMF.pure_bind,if_pos rfl]
  simp only [oracle,ite_true,PMF.bind_map,←PMF.bind_pure_comp,Function.comp_def,PMF.bind_bind,PMF.pure_bind]
  apply congrArg (PMF.bind _)
  funext v
  erw [(allocation C.group T s rep x v fresh m n hm hx (hc v) ht).1,PMF.pure_bind]

noncomputable def second (m n ell : ℕ) (key i g table log : Word) : PMF (Word × Word) :=
  ((probe m n).run (encodeTuple [key,table])).bind fun flag =>
    ((FSCacheTape.machine m n ell).run (encodeTuple [key,table])).bind fun packet =>
      if flag=resultWord none then ((OPRFOneMoreOutputTape.machine n).run (encodeTuple [i,g,log])).map (packet,·)
      else PMF.pure (packet,log)

theorem second_run (C : Codec G Word) (m n ell : ℕ) (s : Cache Word G Word) (x : Word) (g : G)
    (hm : s.second.length≤m) (hl : ell≤n) (hx : (secondKey C.group x g).length≤n)
    (ht : (wire (secondTable C.group s)).length≤n) (hi : (unary (assign s (x,g)).1).length≤n)
    (hg : (C.group g).length≤n) (ho : (output C s).length≤n) :
    second m n ell (secondKey C.group x g) (unary (assign s (x,g)).1) (C.group g)
      (wire (secondTable C.group s)) (output C s) =
      (secondLaw (uniformWord ell) s x g).map fun r =>
        (encodeTuple [r.1,wire (secondTable C.group r.2)],output C r.2) := by
  letI : BEq (Word × G) := by
    letI : BEq Word := instBEqOfDecidableEq
    exact inferInstance
  rw [second,probe_law m n _ _ (by simpa [secondTable] using hm) hx ht,
    second_lookup,digest C.group m n ell s x g hm hl hx ht,PMF.pure_bind,PMF.bind_map]
  unfold secondLaw
  cases hit : s.second.lookup (x,g) with
  | none =>
    simp only [Option.map_none,ite_true,PMF.bind_map,PMF.map_comp,←PMF.bind_pure_comp,Function.comp_def,PMF.bind_bind,PMF.pure_bind]
    apply congrArg (PMF.bind _)
    funext v
    rw [fresh_output C s x g v n hi hg ho,PMF.pure_bind]
  | some v =>
    have ne : resultWord (some (false,v)) ≠ resultWord none := by
      intro eq;have hh := encodeTuple_injective eq
      change [[true],[false],v]=[[],[],[]] at hh
      simp at hh
    simp [ne]

end Foundations.OPRFOneMoreCacheExecution
