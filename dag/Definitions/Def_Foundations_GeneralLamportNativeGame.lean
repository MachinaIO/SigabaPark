import Definitions.Def_Foundations_GeneralLamportNative

/-! Exact native forgery experiment for compressed keys, expressed using its
ordered preimage table. The attack is the original one-channel machine,
including invalid and repeated requests. A malformed or stale output is scored
false in either representation. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
abbrev Log := List (W × W)

noncomputable def oracle (a : Config) (xs : List W) :
    Fin 1 × W → StateT Log PMF W := fun q log =>
  if Signature.IsMsg a.q q.2 ∧ (some 1 : Option ℕ).all (fun n => decide (log.length<n)) = true then
    let reply := encodeTuple (select (mask (a.P q.2)) xs)
    PMF.pure (reply,log++[(q.2,reply)])
  else PMF.pure ([],log)

theorem oracle_eq (a : Config) (k : W) (hk : k.length=a.p.keyLen) :
    Signature.signOracle a.q a.impl (some 1) k=oracle a (a.entries k) := by
  funext q log
  unfold Signature.signOracle oracle
  split_ifs with h
  · rw [a.sign k q.2 hk h.1,PMF.pure_map];rfl
  · rfl

open Classical in
noncomputable def score (a : Config) (ys : List W) (r : W × Log) : Bool :=
  match decodeArgs 2 r.1 with
  | some [m,σ] => decide (Signature.IsMsg a.q m ∧ Accepts a.p.outLen a.f (a.targets ys m) σ ∧
      m∉r.2.map Prod.fst)
  | _ => false

noncomputable def tableGame (a : Config) (A : Machine 1) (xs : List W) :=
  let ys := xs.map a.f
  (A.runWith (oracle a xs) (encodeTuple [Signature.paramsWord a.q,encodeTuple ys]) []).map (score a ys)

open Classical in
noncomputable def outcomeBit (q : Signature.Params) (o : Signature.Outcome) := decide (Signature.Wins q o)

theorem forgery_game (a : Config) (A : Machine 1) :
    (Signature.forgeExp a.q a.impl (some 1) A).map (outcomeBit a.q) =
      (uniformWord a.p.keyLen).bind (fun k => tableGame a A (a.entries k)) := by
  classical
  unfold Signature.forgeExp
  rw [a.keyGen,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hk' := BitString.length_of_mem_support_uniformList hk
  simp only [Function.comp_apply,oracle_eq a k hk',PMF.map_bind]
  unfold tableGame Config.publicKey
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  simp only [Function.comp_apply]
  unfold score
  split
  · rename_i m σ hd
    have hlen : ((a.entries k).map a.f).length=a.ids.length := by simp [Config.entries]
    have hw : ∀ y∈(a.entries k).map a.f,y.length=a.p.outLen := by
      intro y hy;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact a.images _ (a.words k hk' _ hi)
    by_cases hm : Signature.IsMsg a.q m
    · rw [a.verify m σ _ hm hlen hw,PMF.pure_map,PMF.pure_map]
      by_cases ha : Accepts a.p.outLen a.f (a.targets ((a.entries k).map a.f) m) σ <;>
        simp [Verify.verdict,ha,hm,outcomeBit,Signature.Wins,hd]
    · rw [PMF.map_comp]
      simp [outcomeBit,Signature.Wins,Function.comp_def,hm,hd];exact PMF.map_const .. 
  · simp only [PMF.pure_map];congr 1
    exact @decide_eq_false (Signature.Wins a.q (none,r.2,[])) (Classical.propDecidable _) (fun h => h)

end Foundations.GeneralLamport.Native
