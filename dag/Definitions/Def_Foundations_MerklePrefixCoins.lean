import Definitions.Def_Foundations_MerkleTranscriptAtom
import CslibFrontier.Probability.PMF.Uniform

/-! # Random prefix keys and chronological slots at a transcript atom

The restriction of either uniform table to the actually visited nodes is
uniform, even with duplicate visits. The comparison is made separately at
each complete transcript, so querying a path can depend on prior signatures. -/
namespace Foundations.MerklePrefixCoins
open Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreeOracle MerkleTreePlantedNode
open MerkleTranscriptAtom MerkleSlotKeys MerkleIndexedForger
variable {E I K S W C Coins α : Type} [DecidableEq I] [Fintype Coins] [Nonempty Coins]

def nodes (log : Log I W) : Finset (List I) := insert [] (order log).toFinset

theorem rootIndex (log : Log I W) : (order log).idxOf [] = 0 := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨p,m⟩ := e
    cases p with
    | nil => exact ih
    | cons => simp [order,touched]

theorem rootMem (log : Log I W) : order log ≠ [] → [] ∈ order log := by
  induction log with
  | nil => simp [order]
  | cons e es ih =>
    obtain ⟨p,m⟩ := e
    cases p with
    | nil => exact ih
    | cons => simp [order,touched]

noncomputable def ordinal (log : Log I W) {N : ℕ} [NeZero N] (cap : (order log).length≤N) :
    ↥(nodes log) ↪ Fin N := by
  classical
  have valid (v : ↥(nodes log)) : v.val=[] ∨ v.val∈order log := by simpa [nodes] using v.property
  by_cases hd : order log=[]
  · exact ⟨fun _ => 0,fun u v _ => Subtype.ext ((by simpa [hd] using valid u : u.val=[]).trans
        (by simpa [hd] using valid v : v.val=[]).symm)⟩
  · have mem (v : ↥(nodes log)) : v.val∈order log := (valid v).elim (fun h => h ▸ rootMem log hd) id
    exact ⟨fun v => ⟨_,(List.idxOf_lt_length_of_mem (mem v)).trans_le cap⟩,fun u v h =>
      Subtype.ext ((List.idxOf_inj (mem u)).mp (congrArg Fin.val h))⟩

theorem ordinal_val (log : Log I W) {N : ℕ} [NeZero N] (cap : (order log).length≤N)
    (v : ↥(nodes log)) : (ordinal log cap v).val = (order log).idxOf v.val := by
  classical
  by_cases h : order log=[] <;> simp [ordinal,h] <;> rfl

noncomputable def extend (s : Finset (List I)) (gen : Coins → K × S) (fallback : K × S)
    (t : ↥s → Coins) (v : List I) := if h : v∈s then gen (t ⟨v,h⟩) else fallback

noncomputable def atomGame (keys : List I → K × S) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) α) :=
  ProbOracleComp.runWith (logger (byNode keys serial sign)) (A (keys []).1) []

theorem treeAtom (a b : List I → K × S) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) α) (log : Log I W) (o : α)
    (he : ∀ v∈nodes log,a v=b v) :
    atomGame a serial sign A (o,log) = atomGame b serial sign A (o,log) := by
  unfold atomGame
  rw [he [] (by simp [nodes])]
  apply atom
  rintro l ⟨m,p⟩ rest rfl
  apply path_agrees
  exact fun v hv => he v (by simp [nodes,order,hv])

theorem mixture [Fintype E] [DecidableEq E] (code : List I → E) (gen : Coins → K × S) (fallback : K × S)
    {N : ℕ} [NeZero N] (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) α) (log : Log I W) (o : α)
    (cap : (order log).length≤N) (inj : Set.InjOn code (nodes log)) :
    ((uniformOfFintype (E → Coins)).bind fun t => atomGame (fun v => gen (t (code v))) serial sign A) (o,log) =
    ((uniformOfFintype (Fin N → Coins)).bind fun t =>
      let keys := pool gen fallback t
      ProbOracleComp.runWith (logger (bySlot keys serial sign)) (A (keys 0).1) []) (o,log) := by
  classical
  let V := nodes log
  let e : ↥V ↪ E := ⟨fun v => code v.val,fun u v h => Subtype.ext (inj u.property v.property h)⟩
  let i := ordinal log cap
  let run := fun (c : ↥V → Coins) => atomGame (extend V gen fallback c) serial sign A
  have hroot : []∈V := by simp [V,nodes]
  calc
    _ = ((uniformOfFintype (E → Coins)).bind fun t => run (fun v => t (e v))) (o,log) := by
      simp only [PMF.bind_apply]
      congr 1;funext t;congr 1
      apply treeAtom
      intro v hv;simp [extend,V,hv,e];rfl
    _ = ((uniformOfFintype (↥V → Coins)).bind run) (o,log) := by
      rw [← uniformOfFintype_pi_map_comp_embedding (α:=Coins) e,PMF.bind_map];rfl
    _ = ((uniformOfFintype (Fin N → Coins)).bind fun t => run (fun v => t (i v))) (o,log) := by
      rw [← uniformOfFintype_pi_map_comp_embedding (α:=Coins) i,PMF.bind_map];rfl
    _ = _ := by
      simp only [PMF.bind_apply]
      congr 1;funext t;congr 1
      let tr := extend V gen fallback (fun v => t (i v))
      let ks := pool gen fallback t
      have hkey (v : List I) (hv : v∈V) : ks ((order log).idxOf v) = tr v := by
        have he := ordinal_val log cap ⟨v,hv⟩
        have ht := (i ⟨v,hv⟩).isLt
        change (i ⟨v,hv⟩).val = _ at he
        rw [he] at ht
        simp only [ks,pool,ht,dite_true,tr,extend,hv]
        congr 2;exact Fin.ext he.symm
      have root := hkey [] hroot
      rw [rootIndex] at root
      change atomGame tr serial sign A (o,log) = _
      unfold atomGame
      rw [← root]
      symm
      exact pathAtom ks tr serial sign (A (ks 0).1) log (fun v hv => hkey v (by simp [V,nodes,hv])) o

end Foundations.MerklePrefixCoins
