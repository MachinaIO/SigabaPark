import Definitions.Def_Foundations_FDHAdaptiveJournal

/-! # Generated-key adaptive ROM forgery as a bounded reveal tree
The comparison is required only for keys in the support of the native
generator at the sampled table. Each replay uses the original clock's
private coins and at most that many signing requests. -/
namespace Foundations.FDHAdaptiveReplay
open Classical SigabaNeo Cslib ROM FDHMachineStrategy FDHAdaptiveJournal
open FDHGeneratedKeyGame FDHSignatureExperiment FDHWholeOracle
variable {I X Y : Type} [DecidableEq I]

noncomputable def verify (decode : Word → Option I) (root : Word → Option X)
    (test : I → X → Bool) (m s : Word) : Bool :=
  ((do return test (← decode m) (← root s))).getD false

noncomputable def parse (decode : Word → Option I) (root : Word → Option X)
    (out : Word) : Option (I × X) :=
  match decodeArgs 2 out with
  | some [m,s] => do return (← decode m,← root s)
  | _ => none

theorem score (p : Signature.Params) (c : Codec I X Y) (root : Word → Option X)
    (test : I → X → Bool) (bad : I × X) (reject : test bad.1 bad.2=false)
    (enc : I → Word) (inj : Function.Injective enc)
    (canonical : ∀ x j,c.message x=some j → enc j=x)
    (domain : ∀ x,Signature.IsMsg p x ↔ (c.message x).isSome)
    (candidate : ∀ x,c.candidate x=(parse c.message root x).getD bad)
    (out : Word) (l : RevealInversion.Transcript I X) :
    accepted p (verify c.message root test) out (journal enc c.signature l) =
      decide ((c.candidate out).1∉l.map Prod.fst ∧ test (c.candidate out).1 (c.candidate out).2=true) := by
  have fresh (j : I) : enc j∈(journal enc c.signature l).map Prod.fst ↔ j∈l.map Prod.fst := by
    simp only [journal,List.map_reverse,List.map_map,List.mem_reverse,List.mem_map,Function.comp_apply]
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨r,hr,inj h⟩
    · rintro ⟨r,hr,h⟩
      exact ⟨r,hr,congrArg enc h⟩
  rw [candidate]
  unfold accepted parse
  split
  next m s eq =>
    cases hm : c.message m with
    | none => simp [eq,hm,verify,domain,reject]
    | some j =>
      cases hs : root s with
      | none => simp [eq,hm,hs,verify,domain,reject]
      | some x =>
        have mem := fresh j
        rw [canonical _ _ hm] at mem
        simp [eq,hm,hs,verify,domain,mem,and_comm]
  next h => simp_all [reject]

theorem replay (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (A : Machine 2) (c : Values h → Word × Word → Codec I X Y)
    (ys : Values h → Word × Word → I → Y) (v : Values h → Word × Word → I → X)
    (root : Word → Option X) (test : Values h → Word × Word → I → X → Bool)
    (bad : I × X) (enc : I → Word) (inj : Function.Injective enc)
    (localLaws : ∀ f k,k∈(eval h f (keys i p)).support →
      (∀ x,Signature.IsMsg p x ↔ ((c f k).message x).isSome) ∧
      (∀ x j,(c f k).message x=some j → enc j=x) ∧
      (∀ x,(c f k).hash (ys f k) x=read h f (true,x)) ∧
      (∀ x j,(c f k).message x=some j →
        eval h f (first i Signature.Alg.sign p [k.2,x])=PMF.pure ((c f k).signature (v f k j))) ∧
      (∀ m s,eval h f (first i Signature.Alg.verify p [k.1,m,s])=
        PMF.pure (encBit (verify (c f k).message root (test f k) m s))) ∧
      (∀ x,(c f k).candidate x=(parse (c f k).message root x).getD bad) ∧ test f k bad.1 bad.2=false) :
    (ROMSignature.forgeExp h p i none A).map (fun z => decide (Signature.Wins p z)) =
      (Probability.PMF.pi (fun _ : Address h.maxInput => Probability.PMF.uniformOfFintype (BitString h.outLen))).bind
      fun f => (eval h f (keys i p)).bind fun k => (uniformWord A.time).map fun coins =>
        RSAFDHMachineGame.checked (fun j x => test f k j x=true)
          (RevealInversion.run (strategy (c f k) A (encodeTuple [Signature.paramsWord p,k.1]) coins)
            (ys f k) (fun j => some (v f k j)) (A.time+1) []) := by
  rw [generated,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext f
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  obtain ⟨domain,can,hash,sg,ver,parsed,reject⟩ := localLaws f k hk
  rw [fixedScore _ _ _ _ _ _ _ _ _ _ domain can hash sg _ ver]
  simp_rw [score p (c f k) root (test f k) bad reject enc inj can domain parsed]
  exact RSAFDHMachineGame.native (c f k) A _ (ys f k) (v f k) (fun j x => test f k j x=true) 
end Foundations.FDHAdaptiveReplay
