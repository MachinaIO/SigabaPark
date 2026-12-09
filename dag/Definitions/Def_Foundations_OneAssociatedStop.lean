import Definitions.Def_Foundations_OneAssociatedWire
import Definitions.Def_Foundations_OneAssociatedSemantic
import Definitions.Def_Foundations_RejectionGuessBound

/-! The signing-channel adversary for the selected decryption query. It
generates the encryption locally, makes at most one admitted signing query,
and retains the signed pair in the actual MAC host's state. -/
namespace Foundations.OneAssociatedStop
open Cslib SigabaNeo OneAssociatedCandidate OneAssociatedSemantic AuthenticatedRejection
open scoped ENNReal

noncomputable def enc (p : Cipher.Params) (I : Impl Cipher.sig) (k m : W) : ProbComp W := do
  let M := I.machine Cipher.Alg.enc
  let y ← M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (encodeTuple [Cipher.paramsWord p,k,m])
  return (decodeTuple (Cipher.sig Cipher.Alg.enc).outputs.length y).getD 0 []

theorem enc_eq (p : Cipher.Params) (I : Impl Cipher.sig) (k m : W) : ProbComp.eval (enc p I k m) = Cipher.enc p I k m := by
  simp only [enc,ProbComp.eval_bind,ProbComp.eval_pure,Cipher.enc,out1,Impl.run,PMF.map_comp,
    ← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  rfl

noncomputable def select {α : Type} (p : OneAssociatedGame.Params) (I : Impl Cipher.sig) (ke : W) (b : Bool) :
    P 2 α → List Entry → ℕ → P 1 W
  | .pure _,_,_ => pure []
  | .liftBind (.inl n) c,rs,j => .liftBind (.inl n) (fun i => select p I ke b (c i) rs j)
  | .liftBind (.inr q) c,rs,j =>
    if q.1=0 then
      match parse p q.2 (rs.map cipher) with
      | none => select p I ke b (c []) rs j
      | some (l,r,d) => do
        let ct ← ProbOracleComp.sample (enc p.cipher I ke (if b then r else l))
        let tag ← ProbOracleComp.query (0,encodeTuple [ct,d])
        let row := (⟨ct,tag,d⟩ : Entry)
        select p I ke b (c (encodeTuple [ct,tag])) [row] j
    else Nat.casesOn j (pure (OneAssociatedWire.candidate q.2))
      (fun t => select p I ke b (c (deny p q.2 (rs.map cipher))) rs t)

theorem quota {α : Type} (p : OneAssociatedGame.Params) (I : Impl Cipher.sig) (ke : W) (b : Bool)
    (a : P 2 α) (rs : List Entry) (j : ℕ) :
    (select p I ke b a rs j).IsQueryBounded (if rs=[] then 1 else 0) := by
  induction a using PFunctor.FreeM.induction generalizing rs j with
  | pure x => exact .pure _ _
  | lift_bind u c ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases u with n|q
    · exact .liftBind _ _ _ (fun i => ih i rs j)
    · rw [select]
      split
      · cases h : parse p q.2 (rs.map cipher) with
        | none => exact ih [] rs j
        | some v =>
          obtain ⟨l,r,d⟩ := v
          have hrs := (parsed p h).1
          have hn : rs=[] := by simpa using hrs
          subst rs
          change (ProbOracleComp.sample _ >>= _).IsQueryBounded 1
          apply OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m:=1)
          intro ct
          exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) (m:=0)
            (fun t => by simpa using ih (encodeTuple [ct,t]) [⟨ct,t,d⟩] j)
      · cases j with
        | zero => exact .pure _ _
        | succ t => exact ih _ rs t

def Domain (p : OneAssociatedGame.Params) (I : Impl Cipher.sig) (ke : W) :=
  ∀ m, Cipher.IsMsg p.cipher m → ∀ ct ∈ (Cipher.enc p.cipher I ke m).support,
    ∀ d : W, d.length ∈ p.adLens → MAC.IsMsg p.mac (encodeTuple [ct,d])

noncomputable def trial {α : Type} (p : OneAssociatedGame.Params) (I : Impl Cipher.sig) (M : Impl MAC.sig)
    (ke km : W) (b : Bool) (a : P 2 α) (rs : List Entry) (j : ℕ) :=
  ((ProbOracleComp.runWith (MAC.signOracle p.mac M km) (select p I ke b a rs j) (rs.reverse.map signed)).bind
    (fun z => MAC.forgeryWins p.mac M km z.2 z.1)) true

theorem step_sign (p : OneAssociatedGame.Params) (I : Impl Cipher.sig) (M : Impl MAC.sig) (ke km : W)
    (dom : Domain p I ke) (b : Bool) (l r d : W) (hl : Cipher.IsMsg p.cipher l) (hr : Cipher.IsMsg p.cipher r)
    (hd : d.length∈p.adLens) {α : Type} (c : W → P 2 α) (j : ℕ) :
    let next := fun ct tag => select p I ke b (c (encodeTuple [ct,tag])) [⟨ct,tag,d⟩] j
    ((ProbOracleComp.runWith (MAC.signOracle p.mac M km) (do
        let ct ← ProbOracleComp.sample (enc p.cipher I ke (if b then r else l))
        let t ← ProbOracleComp.query (0,encodeTuple [ct,d])
        next ct t) []).bind (fun z => MAC.forgeryWins p.mac M km z.2 z.1)) true =
    RejectionGuess.avg (Cipher.enc p.cipher I ke (if b then r else l)) (fun ct =>
      RejectionGuess.avg (MAC.sign p.mac M km (encodeTuple [ct,d])) (fun t =>
        trial p I M ke km b (c (encodeTuple [ct,t])) [⟨ct,t,d⟩] j)) := by
  dsimp only
  rw [ProbOracleComp.runWith_sample_bind,enc_eq,PMF.bind_bind,PMF.bind_apply]
  unfold RejectionGuess.avg
  apply tsum_congr
  intro ct
  by_cases hc : ct ∈ (Cipher.enc p.cipher I ke (if b then r else l)).support
  · have hm := dom _ (by cases b <;> assumption) ct hc d hd
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,MAC.signOracle,hm,ite_true,PMF.bind_map,
      Function.comp_def,PMF.bind_bind,PMF.bind_apply,trial,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,
      List.map_nil,List.append_nil,signed]
  · rw [PMF.mem_support_iff] at hc
    simp [not_ne_iff.mp hc]

end Foundations.OneAssociatedStop
