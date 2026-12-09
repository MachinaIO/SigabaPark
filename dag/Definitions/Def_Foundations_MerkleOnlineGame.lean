import Definitions.Def_Foundations_MerkleOnlinePath
/-! # The online Merkle challenger for arbitrary adaptive raw clients
Its persistent store is a counter and the serialized visit table. It first
assigns the complete query path and then reads the keys back to issue edge
certificates. The indexed oracle is the only holder of the planted secret. -/
namespace Foundations.MerkleOnlineGame
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing TDFExchange IndexedSignatureTree MerkleTreeOracle MerkleSlotSimulation
open Cascade.RedLookup MerkleOnlineVisits MerkleOnlinePath MerkleVisitTable
abbrev W := List Bool
def extent (ws : List W) := (ws.map List.length).sum
theorem memberBound (ws : List W) (v : W) (hv : v∈ws) : v.length≤extent ws := by
  induction ws with
  | nil => simp at hv
  | cons w ws ih =>
    rcases List.mem_cons.mp hv with rfl|h
    · simp [extent]
    · exact (ih h).trans (by simp [extent])
theorem storage (ws : List W) : ws.length+extent ws≤(encodeTuple ws).length := by
  induction ws with
  | nil => simp [extent,encodeTuple_nil]
  | cons w ws ih =>
    simp only [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,List.length_cons]
    simp [extent] at *;omega
noncomputable def extend (g : ℕ) (pk : W) (pool : ℕ → W × W) : ℕ → W → Visits W → PMF W
  | _,tab,[] => PMF.pure tab
  | i,tab,v::vs =>
    let xs:=fields pool pk i v tab
    ((router (MerkleVisitInsert.appendP (g+extent xs) g).block).run (encodeTuple xs)).bind fun t =>
      extend g pk pool (i+1) t vs
theorem extended (g : ℕ) (pk : W) (pool : ℕ → W × W) (seen vs : Visits W) :
    extend g pk pool seen.length (tape pool pk g seen) vs = PMF.pure (tape pool pk g (seen++vs)) := by
  induction vs generalizing seen with
  | nil => simp [extend]
  | cons v vs ih =>
    let xs:=fields pool pk seen.length v (tape pool pk g seen)
    have step:=MerkleVisitInsert.insertion (g+extent xs) g pool pk seen v (by omega)
      (fun z hz => (memberBound xs z hz).trans (by omega))
    simp only [extend];rw [show (router _).run (encodeTuple (fields pool pk seen.length v (tape pool pk g seen)))=_ from step,PMF.pure_bind]
    simpa [tape,List.append_assoc] using ih (seen++[v])
def store (pool : ℕ → W × W) (pk : W) (g : ℕ) (seen : Visits W) := (seen.length,tape pool pk g seen)
noncomputable def fetchAt (tab : W) (v : List W) :=
  fetch (tab.length+1) tab.length (encodeTuple [encodeTuple v,tab]).length tab v
theorem fetched (pool : ℕ → W × W) (pk : W) (g : ℕ) (seen : Visits W) (v : List W) (hv : v∈seen) :
    fetchAt (tape pool pk g seen) v=PMF.pure (payload pool pk g (seen.idxOf v)) := by
  apply found
  let rs:=rows pool pk g 0 seen
  have bound:=storage (rs.map GGM.encE)
  change _ ≤(tape pool pk g seen).length at bound
  simp only [List.length_map] at bound
  dsimp only [rs] at bound
  refine ⟨hv,by omega,?_,le_rfl⟩
  intro e he
  have len:=memberBound (rs.map GGM.encE) (GGM.encE e) (List.mem_map.mpr ⟨e,he,rfl⟩)
  dsimp only [rs] at len
  change (GGM.encE e).length<_;omega

noncomputable def oracle {U : Type} (pool : ℕ → W × W) (pk : W) (g : ℕ) (serial : W → W) (S : Machine)
    (O : W × W → StateT U PMF W) (q : W × List W) (st : (ℕ × W) × U) := do
  let vs:=touched [] q.2
  let tab ← extend g pk pool st.1.1 st.1.2 vs
  let (out,u) ← path S O (fetchAt tab) serial q.1 [] q.2 st.2
  pure (out,(st.1.1+vs.length,tab),u)
theorem step (pool : ℕ → W × W) (pk sk : W) (g : ℕ) (serial : W → W) (sign : W → W → W → W)
    (S : Machine) (law : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w))
    (q : W × List W) (seen : Visits W) :
    (reference pool pk sk g serial sign q seen).map (fun z=>(z.1,store pool pk g z.2,())) =
      oracle pool pk g serial S (host sign sk) q (store pool pk g seen,()) := by
  unfold reference oracle store
  rw [PMF.pure_map]
  change _=(extend g pk pool seen.length (tape pool pk g seen) (touched [] q.2)).bind _
  rw [extended,PMF.pure_bind]
  change _=(MerkleOnlinePath.path S (host sign sk) (fetchAt (tape pool pk g (seen++touched [] q.2))) serial q.1 [] q.2 ()).bind _
  rw [certify pool pk sk g _ sign S law _ serial q.1 [] q.2 (fun v hv => fetched pool pk g _ v (List.mem_append_right seen hv)),PMF.pure_bind]
  simp [List.length_append]

theorem adaptive (pool : ℕ → W × W) (pk sk : W) (g : ℕ) (serial : W → W) (sign : W → W → W → W)
    (S : Machine) (law : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w))
    {α : Type} (A : ProbOracleComp (SignReply W W W W) α) (seen : Visits W) :
    (ProbOracleComp.runWith (reference pool pk sk g serial sign) A seen).map
        (fun z=>(z.1,store pool pk g z.2,())) =
      ProbOracleComp.runWith (oracle pool pk g serial S (host sign sk)) A (store pool pk g seen,()) :=
  ProbOracleComp.runWith_map_state _ _ (fun s=>(store pool pk g s,())) (step pool pk sk g serial sign S law) A seen
end Foundations.MerkleOnlineGame
