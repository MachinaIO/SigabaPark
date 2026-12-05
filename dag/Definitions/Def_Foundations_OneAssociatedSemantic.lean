import Definitions.Def_Foundations_Impl_SchnorrID_Split
import Definitions.Def_Foundations_OneAssociatedPrivacy
import Definitions.Def_Foundations_Impl_EtM

/-! Theorem 9.5, rejecting hybrid. Compile a two-port adaptive oracle program
to one semantic-security challenge. Local signing runs the actual component
machine with private coins. Only an admitted encryption spends the challenge. -/
namespace Foundations.OneAssociatedSemantic
open Cslib SigabaNeo OneAssociatedGame AuthenticatedRejection
abbrev P (ops : ℕ) (α : Type) := ProbOracleComp (fun _ : Fin ops × OneAssociatedGame.W => OneAssociatedGame.W) α

noncomputable def sign (p : MAC.Params) (I : Impl MAC.sig) (k m : W) : ProbComp W := do
  let M := I.machine MAC.Alg.sign
  let y ← M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (encodeTuple [MAC.paramsWord p,k,m])
  return (decodeTuple (MAC.sig MAC.Alg.sign).outputs.length y).getD 0 []

theorem sign_eq (p : MAC.Params) (I : Impl MAC.sig) (k m : W) :
    ProbComp.eval (sign p I k m) = MAC.sign p I k m := by
  simp only [sign,ProbComp.eval_bind,ProbComp.eval_pure,MAC.sign,out1,Impl.run,PMF.map_comp,
    ← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  rfl

noncomputable def parse (p : Params) (q : W) (cs : History) : Option (W × W × W) := do
  let some [l,r,d] := decodeArgs 3 q | none
  if cs=[] ∧ Cipher.IsMsg p.cipher l ∧ Cipher.IsMsg p.cipher r ∧ l.length=r.length ∧ d.length∈p.adLens
    then return (l,r,d) else none

noncomputable def deny (p : Params) (q : W) (cs : History) : W :=
  match decodeArgs 2 q with
  | some [_,d] => if q∈cs ∨ d.length∉p.adLens then [] else [false]
  | _ => []

noncomputable def route {α : Type} (p : Params) (M : Impl MAC.sig) (km : W) :
    P 2 α → History → P 1 (α × History)
  | .pure a,cs => pure (a,cs)
  | .liftBind (.inl n) k,cs => .liftBind (.inl n) (fun i => route p M km (k i) cs)
  | .liftBind (.inr q) k,cs =>
    if q.1=0 then
      match parse p q.2 cs with
      | none => route p M km (k []) cs
      | some (l,r,d) => do
        let c ← ProbOracleComp.query (0,encodeTuple [l,r])
        let t ← ProbOracleComp.sample (sign p.mac M km (encodeTuple [c,d]))
        let w := encodeTuple [c,t]
        route p M km (k w) [encodeTuple [w,d]]
    else route p M km (k (deny p q.2 cs)) cs

theorem parsed (p : Params) {q cs l r d} (h : parse p q cs=some (l,r,d)) :
    cs=[] ∧ Cipher.IsMsg p.cipher l ∧ Cipher.IsMsg p.cipher r ∧ l.length=r.length ∧ d.length∈p.adLens := by
  unfold parse at h
  rcases he : decodeArgs 3 q with _ | ⟨_ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨w,ws⟩⟩⟩⟩⟩ <;> simp [he] at h
  obtain ⟨h,rfl,rfl,rfl⟩ := h
  exact h

theorem router_eq (p : Params) (M : Impl MAC.sig) (km : W) (ch : W → W → PMF W) (q : Fin 2 × W) (cs : History) :
    OneAssociatedPrivacy.router p M km ch q cs =
      if q.1=0 then match parse p q.2 cs with
      | none => PMF.pure ([],cs)
      | some (l,r,d) => (ch l r).bind fun c => (MAC.sign p.mac M km (encodeTuple [c,d])).map fun t =>
          let w := encodeTuple [c,t]
          (w,[encodeTuple [w,d]])
      else PMF.pure (deny p q.2 cs,cs) := by
  unfold OneAssociatedPrivacy.router
  split
  next h =>
    simp only [h,ite_true,parse]
    rcases he : decodeArgs 3 q.2 with _ | ⟨_ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨w,ws⟩⟩⟩⟩⟩ <;> simp [he]
    split <;> simp_all
  next h =>
    simp only [h,ite_false,deny]
    rcases he : decodeArgs 2 q.2 with _ | ⟨_ | ⟨w,_ | ⟨d,_ | ⟨a,as⟩⟩⟩⟩ <;> rfl

theorem simulate {α : Type} (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (ke km : W) (b : Bool)
    (pg : P 2 α) (cs : History) :
    (ProbOracleComp.runWith (Cipher.ssOracle p.cipher E b ke) (route p M km pg cs) (decide (cs≠[]))).map Prod.fst =
      ProbOracleComp.runWith (OneAssociatedPrivacy.router p M km
        (fun l r => Cipher.enc p.cipher E ke (if b then r else l))) pg cs := by
  induction pg using PFunctor.FreeM.induction generalizing cs with
  | pure a =>
    change (ProbOracleComp.runWith _ (pure (a,cs)) _).map _ = _
    simp [ProbOracleComp.runWith_pure,PMF.pure_map]
  | lift_bind u k ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases u with n | q
    · rw [route,Split.runWith_liftBind_inl,Split.runWith_liftBind_inl,PMF.map_bind]
      exact congrArg _ (funext fun i => ih i cs)
    · rw [Split.runWith_liftBind_inr,router_eq,route]
      split
      next h =>
        simp only [h,ite_true]
        cases hp : parse p q.2 cs with
        | none => simpa using ih [] cs
        | some val =>
          obtain ⟨l,r,d⟩ := val
          obtain ⟨rfl,hl,hr,he,hd⟩ := parsed p hp
          simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,Cipher.ssOracle,
            EtM.decodeArgs_pair,hl,hr,he,and_self,ite_true,decide_not,decide_true,Bool.not_true,
            Bool.false_eq_true,ite_false,PMF.bind_map,PMF.map_bind,ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample,
            sign_eq,PMF.bind_bind,Function.comp_def]
          apply congrArg (PMF.bind _)
          funext c
          apply congrArg (PMF.bind _)
          funext t
          exact ih _ _
      next h => simpa [h] using ih (deny p q.2 cs) cs

theorem quota {α : Type} (p : Params) (M : Impl MAC.sig) (km : W) (pg : P 2 α) (cs : History) :
    ProbOracleComp.IsQueryBounded (route p M km pg cs) (if cs=[] then 1 else 0) := by
  induction pg using PFunctor.FreeM.induction generalizing cs with
  | pure a => exact .pure _ _
  | lift_bind u k ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases u with n | q
    · rw [route]
      exact .liftBind _ _ _ (fun i => ih i cs)
    · rw [route]
      split
      · cases hp : parse p q.2 cs with
        | none => exact ih [] cs
        | some val =>
          obtain ⟨l,r,d⟩ := val
          obtain ⟨rfl,_⟩ := parsed p hp
          refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) (m:=0) (fun c => ?_)
          refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m:=0) (fun t => ?_)
          exact ih _ _
      · exact ih _ cs

theorem averaged (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (A : Machine 2) :
    (OneAssociatedGame.game p E M b true A).map (fun z => (z.1,z.2.1)) =
    (uniformWord p.mac.keyLen).bind fun km => (uniformWord p.cipher.keyLen).bind fun ke =>
      (ProbOracleComp.runWith (Cipher.ssOracle p.cipher E b ke)
        (route p M km (A.machine.runOracle A.time (publicWord p)) []) false).map Prod.fst := by
  rw [OneAssociatedPrivacy.run,keys,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def]
  conv_lhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext km
  apply congrArg (PMF.bind _)
  funext ke
  exact (simulate p E M ke km b (A.machine.runOracle A.time (publicWord p)) []).symm

end Foundations.OneAssociatedSemantic
