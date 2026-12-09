import Definitions.Def_Foundations_OPRFOneMoreOutputTape
import Definitions.Def_Foundations_Cascade_RedLookup

/-! # Bounded persistent cache operations for the one-more DH wrapper (§11.6.3)
The first cache associates an input with its challenge ordinal and group value.
The second cache is keyed by the entire (input, proposed group word) pair. Its
machine draws digest bits locally and serves repeat requests from the table.
Size parameters are bounds on whole encoded tables, including their framing. -/
namespace Foundations.OPRFOneMoreCacheTapes
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView
open FSCacheTape Cascade.RedLookup GGMHM SigabaNeo.Tape.Prog ElGamalM Turing
variable {G : Type} [DecidableEq G]
private abbrev pairBEq : BEq (Word × G) := by
  letI : BEq Word := instBEqOfDecidableEq
  exact inferInstance
attribute [local instance] pairBEq

def groupEntry (code : G ↪ Word) (i : ℕ) (g : G) := encodeTuple [unary i,code g]
def secondKey (code : G ↪ Word) (x : Word) (g : G) := encodeTuple [x,code g]
def secondTable (code : G ↪ Word) (s : Cache Word G Word) : ROM.Table :=
  s.second.map fun e => (secondKey code e.1.1 e.1.2,e.2)

theorem second_lookup (code : G ↪ Word) (s : Cache Word G Word) (x : Word) (g : G) :
    (secondTable code s).lookup (secondKey code x g) = s.second.lookup (x,g) := by
  unfold secondTable
  generalize s.second=t
  induction t with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨⟨a,b⟩,v⟩
    by_cases eq : (x,g)=(a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp [List.lookup]
    · have ne : secondKey code x g ≠ secondKey code a b := by
        intro h
        have hh := encodeTuple_injective h
        exact eq (by simpa [code.injective.eq_iff] using hh)
      simp [List.lookup,beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr ne,ih]

noncomputable def probe (m n : ℕ) := lookupM (n+1) m (4*n+2)
theorem probe_law (m n : ℕ) (T : ROM.Table) (x : Word) (hm : T.length≤m)
    (hx : x.length≤n) (ht : (wire T).length≤n) :
    (probe m n).run (encodeTuple [x,wire T]) = PMF.pure (resultWord ((T.lookup x).map (false,·))) := by
  have he (e) (h : e ∈ FSCacheTape.tagged T) : EntOK (n+1) e := by
    have mem := List.mem_map_of_mem (f:=GGM.encE) h
    have le : ∀ (ws : List Word) (w : Word), w ∈ ws → w.length ≤ (encodeTuple ws).length := by
      intro ws; induction ws with
      | nil => simp
      | cons v vs ih =>
        intro w hw
        simp only [encodeTuple_cons,List.length_append,Turing.MultiTapeTM.length_frame]
        rcases List.mem_cons.mp hw with rfl|hh
        · omega
        · have := ih w hh;omega
    exact Nat.lt_succ_of_le ((le _ _ mem).trans ht)
  rw [probe,show wire T=tableWord (FSCacheTape.tagged T) from rfl,run_lookupM _ _ _ _ _ (by simpa [FSCacheTape.tagged] using hm) he
    (by rw [PRFMAC.length_two];change 2*x.length+2*(wire T).length+2≤_;omega),FSCacheTape.lookup]

theorem install_first (code : G ↪ Word) (m n : ℕ) (T : ROM.Table) (x : Word) (i : ℕ) (g : G)
    (fresh : T.lookup x=none) (hm : T.length≤m) (hx : x.length≤n)
    (hg : (groupEntry code i g).length≤n) (ht : (wire T).length≤n) :
    (given m n).run (encodeTuple [x,wire T,groupEntry code i g]) =
      PMF.pure (encodeTuple [groupEntry code i g,wire ((x,groupEntry code i g)::T)]) :=
  install_law _ _ _ _ _ fresh hm hx hg ht

theorem digest (code : G ↪ Word) (m n ell : ℕ) (s : Cache Word G Word) (x : Word) (g : G)
    (hm : s.second.length≤m) (hl : ell≤n) (hx : (secondKey code x g).length≤n)
    (ht : (wire (secondTable code s)).length≤n) :
    (FSCacheTape.machine m n ell).run (encodeTuple [secondKey code x g,wire (secondTable code s)]) =
      (secondLaw (uniformWord ell) s x g).map (fun r => encodeTuple [r.1,wire (secondTable code r.2)]) := by
  let k := secondKey code x g
  let T := secondTable code s
  let h : ROM.Params := ⟨n,ell⟩
  let st : ROM.State := {table:=T}
  have hh := hash_law h false m n st k hx (by simpa [st,T,secondTable] using hm) hl hx ht
  change (FSCacheTape.machine m n ell).run _ = _ at hh
  rw [hh]
  unfold secondLaw
  cases e : s.second.lookup (x,g) with
  | none =>
    rw [hash_fresh h false k st hx ((second_lookup code s x g).trans e)]
    simp [PMF.map_comp,Function.comp_def,h,e,secondTable,putSecond,program,record,st,T,k]
  | some v =>
    rw [hash_hit h false k v st hx ((second_lookup code s x g).trans e)]
    simp [record,st,T,e]

end Foundations.OPRFOneMoreCacheTapes
