import Definitions.Def_Foundations_OkamotoPrivateHost
import Definitions.Def_Foundations_OkamotoHostSample

namespace Foundations.OkamotoHostKeys
open SigabaNeo Cslib DLog ShamirRoot OkamotoClockedInverter OkamotoPublicRouting
open OkamotoPrivateHost (Config Word enc)
private theorem combine {α : Type} (M N : Machine) (w : Word) (D : PMF α) (start : α → Word)
    (out : α → PMF Word) (one : M.run w=D.map start) (two : ∀ x∈D.support,N.run (start x)=out x) :
    (M.andThenLin N).run w=D.bind out := by
  rw [Machine.run_andThenLin,one,PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support D _ _ two
noncomputable def machine (P : ZpParams) (t : ℕ) (i : Config) := (setupKey P t).M.andThenLin (OkamotoPrivateHost.machine i)
theorem run {S : Type} (i : Config) (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (t : ℕ)
    (init : ZMod P.q × ZMod P.q → S) (pk sk : S → Word) (Good : S → Prop)
    (pack : ∀ ab,pk (init ab)=key P v h ab ∧ sk (init ab)=hidden P v h ab)
    (start : ∀ ab∈(Okamoto.drawPair P.q t).support,Good (init ab))
    (O : Fin 5 × Word → StateT S PMF Word)
    (cap : ∀ s,Good s → (enc pk sk s).length ≤ i.S) (readable : ∀ s,Good s → (pk s).length ≤ i.U)
    (localCall : ∀ j q s,q.length≤(OkamotoPrivateHost.fetcher i).time → Good s →
      (i.ports j).run (encodeTuple [q,enc pk sk s])=(O (j,q) s).map (fun z => encodeTuple [z.1,enc pk sk z.2]))
    (inv : ∀ j q s,q.length≤(OkamotoPrivateHost.fetcher i).time → Good s → ∀ z∈(O (j,q) s).support,
      Good z.2 ∧ z.1.length ≤ i.L) :
    (machine P t i).run (P.elt h.val)=(Okamoto.drawPair P.q t).bind fun ab =>
      (i.A.runWith O (key P v h ab) (init ab)).map fun z => Inline.pairOut z.1 (enc pk sk z.2) := by
  apply combine (setupKey P t).M (OkamotoPrivateHost.machine i) _ (Okamoto.drawPair P.q t)
    (fun ab => encodeTuple [key P v h ab,hidden P v h ab]) _ (sample P v t h)
  intro ab hab
  have eqk := (pack ab).1
  have eqs := (pack ab).2
  have eq : enc pk sk (init ab)=encodeTuple [key P v h ab,hidden P v h ab] :=
    congrArg₂ (fun x y => encodeTuple [x,y]) eqk eqs
  exact (congrArg (OkamotoPrivateHost.machine i).run eq.symm).trans
    ((OkamotoPrivateHost.run i O pk sk Good cap readable localCall inv (init ab) (start ab hab)).trans
      (congrArg (fun word => (i.A.runWith O word (init ab)).map fun z => Inline.pairOut z.1 (enc pk sk z.2)) eqk))
end Foundations.OkamotoHostKeys
