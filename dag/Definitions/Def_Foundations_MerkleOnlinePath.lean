import Definitions.Def_Foundations_MerkleOnlineVisits
/-! # Signing a complete Merkle path with a live planted-key oracle
The interpreter reads parent and child keys from the serialized table. Local
certificates use the indexed signing machine. Only the tagged parent calls
the live host, using exactly the indexed message attached to that edge. -/
namespace Foundations.MerkleOnlinePath
open SigabaNeo Cslib IndexedSignatureTree MerkleTreeOracle MerkleSlotSimulation MerkleVisitTable
open Cascade.RedLookup MerkleOnlineVisits
abbrev W := List Bool
noncomputable def parts (w : W) : Bool × W :=
  let r:=decodeTuple 3 w
  ((r.getD 1 [])==[true],r.getD 2 [])
noncomputable def pub (r : Bool × W) := if r.1 then r.2 else (decodeTuple 2 r.2).getD 0 []
noncomputable def secret (r : Bool × W) := (decodeTuple 2 r.2).getD 1 []
noncomputable def fetch (Be slots B : ℕ) (tab : W) (v : List W) :=
  ((lookupM Be slots B).run (encodeTuple [encodeTuple v,tab])).map parts
def Good (Be slots B : ℕ) (pool : ℕ → W × W) (pk : W) (g : ℕ) (seen : Visits W) (v : List W) :=
  v∈seen ∧ (rows pool pk g 0 seen).length≤slots ∧ (∀ e∈rows pool pk g 0 seen,GGMHM.EntOK Be e) ∧
    (encodeTuple [encodeTuple v,tape pool pk g seen]).length≤B
theorem found (Be slots B : ℕ) (pool : ℕ → W × W) (pk : W) (g : ℕ) (seen : Visits W) (v : List W)
    (h : Good Be slots B pool pk g seen v) :
    fetch Be slots B (tape pool pk g seen) v=PMF.pure (payload pool pk g (seen.idxOf v)) := by
  obtain ⟨hv,hc,he,hb⟩:=h
  rw [fetch,tape,run_lookupM _ _ _ _ _ hc he hb,first,if_pos hv,Nat.zero_add,PMF.pure_map]
  generalize payload pool pk g (seen.idxOf v)=r
  obtain ⟨b,w⟩:=r
  have dec:=decodeTuple_encodeTuple [[true],[b],w]
  cases b <;> simp_all [parts,resultWord,List.getD]
noncomputable def issue {U : Type} (S : Machine) (O : W × W → StateT U PMF W) (r : Bool × W) (i m : W) (s : U) :=
  if r.1 then O (i,m) s else (S.run (encodeTuple [secret r,i,m])).map fun cert => (cert,s)
noncomputable def path {U : Type} (S : Machine) (O : W × W → StateT U PMF W)
    (F : List W → PMF (Bool × W)) (serial : W → W) (m : W) :
    List W → List W → U → PMF (PathSig W W × U)
  | _,[],u => PMF.pure (([],none),u)
  | v,[i],u => do
    let parent ← F v
    let (c,s) ← issue S O parent i m u
    pure (([],some c),s)
  | v,i::j::rest,u => do
    let child ← F (v++[i])
    let parent ← F v
    let (c,s) ← issue S O parent i (serial (pub child)) u
    let (tail,s') ← path S O F serial m (v++[i]) (j::rest) s
    pure (((pub child,c)::tail.1,tail.2),s')

private theorem idxCompat {α : Type} [DecidableEq α] (a b : BEq α) [ha : @LawfulBEq α a] [hb : @LawfulBEq α b]
    (n : α) (l : List α) : @List.idxOf α a n l=@List.idxOf α b n l := by
  have eq : a=b := by
    apply congrArg BEq.mk
    funext x y
    exact (@Bool.beq_eq_decide_eq α a ha _ x y).trans (@Bool.beq_eq_decide_eq α b hb _ x y).symm
  rw [eq]
private theorem pairKey (pool : ℕ → W × W) (pk sk : W) (g : ℕ) (seen : Visits W) (n : List W) :
    paired pool pk sk g seen n=(if seen.idxOf n=g then (pk,sk) else pool (seen.idxOf n)) := by
  unfold paired
  apply congrArg (fun i:ℕ=>if i=g then (pk,sk) else pool i)
  exact idxCompat _ _ _ _
theorem certify (pool : ℕ → W × W) (pk sk : W) (g : ℕ) (seen : Visits W)
    (sign : W → W → W → W) (S : Machine) (localLaw : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w))
    (F : List W → PMF (Bool × W)) (serial : W → W) (m : W) (v p : List W)
    (read : ∀ n∈touched v p,F n=PMF.pure (payload pool pk g (seen.idxOf n))) :
    path S (host sign sk) F serial m v p ()=PMF.pure (signPath (paired pool pk sk g seen) serial sign m v p,()) := by
  have pair (n : List W) : pub (payload pool pk g (seen.idxOf n))=(paired pool pk sk g seen n).1 := by
    rw [pairKey]
    have dec : decodeTuple 2 (encodeTuple [(pool (seen.idxOf n)).1,(pool (seen.idxOf n)).2])=_ :=
      decodeTuple_encodeTuple [(pool (seen.idxOf n)).1,(pool (seen.idxOf n)).2]
    by_cases h : seen.idxOf n=g <;> simp [payload,pub,List.getD,h,dec]
  have cert (n : List W) (i w : W) : issue S (host sign sk) (payload pool pk g (seen.idxOf n)) i w ()=
      PMF.pure (sign (paired pool pk sk g seen n).2 i w,()) := by
    rw [pairKey]
    have dec : decodeTuple 2 (encodeTuple [(pool (seen.idxOf n)).1,(pool (seen.idxOf n)).2])=_ :=
      decodeTuple_encodeTuple [(pool (seen.idxOf n)).1,(pool (seen.idxOf n)).2]
    by_cases h : seen.idxOf n=g <;> simp [payload,issue,host,secret,List.getD,localLaw,h,dec]
  induction p generalizing v with
  | nil => rfl
  | cons i rest ih =>
    cases rest with
    | nil => simp [path,signPath,read v (by simp [touched]),cert]
    | cons j rest =>
      have tail := ih (v++[i]) (fun n hn=>read n (List.mem_cons_of_mem _ hn))
      simp [path,signPath,read v (by simp [touched]),read (v++[i]) (by simp [touched]),pair,cert,tail]
end Foundations.MerkleOnlinePath
