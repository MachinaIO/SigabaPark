import Definitions.Def_Foundations_CramerShoup_RedLogStep

/-! # Executing a normalized request and continuation on reachable packets -/
namespace Foundations.CSM.ExchangeStep
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace CramerShoup
open Physical ExchangeRoutine
variable (C : Comp)

theorem pre {V : Type} (M : Machine) (I : Word) (μ : PMF V) (a s : V → Word)
    (hr : M.run I = μ.map (fun v => encodeTuple [a v,s v]))
    (hf : ∀ v ∈ μ.support, (a v).length < nn C ∧ (s v).length < nn C) :
    (TotalReturn.wrap C false M).run I = μ.map (fun v => encodeTuple [a v,s v]) := by
  have h := LogStep.accept_output C M I μ a s hr hf
  unfold output at h
  rw [TotalReturn.wrap_step,show (M.run I).map (TotalReturn.pair C) = _ from h,PMF.map_comp]; rfl

theorem external {U V : Type} {ops : ℕ} (host : Fin ops × Word → StateT U PMF Word) (op : Fin ops)
    (init : Bool) (M N : Machine) (L lim : ℕ) (q st : Word) (u : U) (μ : PMF V) (a s : V → Word)
    (hr : M.run (LocalRoutine.input init st (q.take (L+1))) = μ.map (fun v => encodeTuple [a v,s v]))
    (hf : ∀ v ∈ μ.support, (a v).length < nn C ∧ (s v).length < nn C) :
    exchangeO C host op init M N L lim q st u =
    μ.bind fun v => (host (op,a v) u).bind fun (ans,u') =>
       (output C init N (MultiTapeTM.frame (ans.take (CommitQuery.limit C lim)) ++ s v)).map
         fun z => (z.1,z.2,u') := by
  rw [exchangeO, pre C M _ μ a s hr hf,PMF.bind_map]
  simp only [Function.comp_def,returned,req,cont,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_nil]

end Foundations.CSM.ExchangeStep
