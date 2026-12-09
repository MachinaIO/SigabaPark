import Definitions.Def_Foundations_SealedTagExtraction
import Definitions.Def_Foundations_SealedTagPRF

/-! Single-signature simulator for the selected reused IV. The signing host
sees the message at the selected position only. A full pad row is retained
there so the eventual payload may be longer than the original encryption. -/
namespace Foundations.SealedTagOneSignature
open Cslib SigabaNeo Probability.PMF SealedTagExtraction
abbrev W := List Bool
structure Row where
  iv : W
  payload : W
  kept : Option ((W × W) × W)
abbrev History := List Row
def signed (s : History) := s.reverse.filterMap (fun r => r.kept.map Prod.fst)
def record (keep : Bool) (m t iv pad : W) : Row :=
  ⟨iv,OTP.xorWord (m++t) pad,if keep then some ((m,t),pad) else none⟩
def wire (r : Row) := encodeTuple [r.iv,r.payload]
theorem history (s : History) (keep : Bool) (m t iv pad : W) :
    signed (record keep m t iv pad::s)= signed s ++ (if keep then [(m,t)] else []) := by
  cases keep <;> simp [signed,record,List.filterMap_append]

noncomputable def candidate (n t : ℕ) (w : W) (s : History) : W :=
  match decodeArgs 2 w with
  | some [iv,u] =>
    if w ∈ s.map wire ∨ u.length<t ∨ n<u.length then [] else
    match s.reverse.find? (fun r => r.iv==iv) with
    | some r => match r.kept with
      | some (_,pad) =>
        let z := SealedTagExtraction.candidate t u pad
        encodeTuple [z.1,z.2]
      | none => []
    | none => []
  | _ => []

abbrev P (α : Type) := SealedTagPRF.Source α
noncomputable def route {α : Type} (p : MAC.Params) (v n t j : ℕ) : P α → History → P (α × History)
  | .pure a,s => pure (a,s)
  | .liftBind (.inl m) c,s => .liftBind (.inl m) fun i => route p v n t j (c i) s
  | .liftBind (.inr q) c,s =>
    if MAC.IsMsg p q.2 then do
      let z ← ProbOracleComp.sample (ProbComp.uniform (BitString v × BitString n))
      let keep := decide (s.length=j)
      let y ← if keep then ProbOracleComp.query (0,q.2) else pure (List.replicate t false)
      let r := record keep q.2 y (PRF.funWord z.1) (PRF.funWord z.2)
      route p v n t j (c (wire r)) (r::s)
    else route p v n t j (c []) s

noncomputable def localOracle (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (zero : Bool)
    (q : Fin 1 × W) (s : History) : PMF (W × History) :=
  if MAC.IsMsg p q.2 then
    (uniformOfFintype (BitString v × BitString n)).bind fun z =>
    let keep := decide (s.length=j)
    (if zero && !keep then PMF.pure (List.replicate t false) else MAC.sign p I k q.2).map fun y =>
      let r := record keep q.2 y (PRF.funWord z.1) (PRF.funWord z.2)
      (wire r,r::s)
  else PMF.pure ([],s)

theorem quota {α : Type} (p : MAC.Params) (v n t j : ℕ) (a : P α) (s : History) :
    (route p v n t j a s).IsQueryBounded (if s.length≤j then 1 else 0) := by
  induction a using PFunctor.FreeM.induction generalizing s with
  | pure x => exact .pure _ _
  | lift_bind u c ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases u with m|q
    · exact .liftBind _ _ _ (fun i => ih i s)
    · rw [route]
      split
      · have aux {β γ : Type} (μ : ProbComp β) (f : β → P γ) (N : ℕ) (h : ∀ x, (f x).IsQueryBounded N) :
            ((ProbOracleComp.sample μ >>= f) : P γ).IsQueryBounded N := by
          simpa only [Nat.zero_add] using OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample μ) h
        apply aux
        intro z
        by_cases hj : s.length=j
        · simp only [hj,le_refl,ite_true,decide_true]
          apply OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) (m:=0)
          intro u
          simpa only [List.length_cons,hj,Nat.not_succ_le_self,ite_false] using ih _ (record true q.2 u (PRF.funWord z.1) (PRF.funWord z.2)::s)
        · simp only [hj,decide_false,Bool.false_eq_true,ite_false,pure_bind]
          exact (ih _ _).mono (by simp only [List.length_cons]; split <;> split <;> omega)
      · exact ih [] s

theorem simulation {α : Type} (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (a : P α) (s : History) :
    ProbOracleComp.runWith (MAC.signOracle p I k) (route p v n t j a s) (signed s) =
      (ProbOracleComp.runWith (localOracle p I k v n t j true) a s).map (fun z => (z,signed z.2)) := by
  induction a using PFunctor.FreeM.induction generalizing s with
  | pure x =>
    change (PMF.pure ((x,s),signed s)) = (PMF.pure (x,s)).map _
    rw [PMF.pure_map]
  | lift_bind u c ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases u with m|q
    · rw [route,Split.runWith_liftBind_inl,Split.runWith_liftBind_inl,PMF.map_bind]
      exact congrArg _ (funext fun i => ih i s)
    · rw [route,Split.runWith_liftBind_inr]
      by_cases hm : MAC.IsMsg p q.2
      · simp only [hm,ite_true,ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,localOracle,
          PMF.bind_bind,PMF.map_bind]
        apply congrArg (PMF.bind _)
        funext z
        by_cases hj : s.length=j
        · simp only [hj,decide_true,ite_true,Bool.not_true,Bool.true_and,Bool.false_eq_true,ite_false,
            ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,MAC.signOracle,hm,PMF.bind_map,Function.comp_def]
          apply congrArg (PMF.bind _)
          funext y
          simpa only [history,ite_true] using ih _ (record true q.2 y (PRF.funWord z.1) (PRF.funWord z.2)::s)
        · simp only [hj,decide_false,Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_and,ite_true,pure_bind,
            PMF.bind_map,PMF.pure_bind,PMF.pure_map,Function.comp_def]
          have h := ih (wire (record false q.2 (List.replicate t false) (PRF.funWord z.1) (PRF.funWord z.2))) (record false q.2 (List.replicate t false) (PRF.funWord z.1) (PRF.funWord z.2)::s)
          simpa only [history,Bool.false_eq_true,ite_false,List.append_nil] using h
      · simpa only [hm,ite_false,localOracle,PMF.pure_bind] using ih [] s

noncomputable def forger (p : MAC.Params) (v n t j : ℕ) (A : Machine 1) (w : W) : P W := do
  let z ← route p v n t j (A.machine.runOracle A.time w) []
  return candidate n t z.1 z.2

theorem experiment (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (A : Machine 1) (w : W) :
    (forger p v n t j A w).IsQueryBounded 1 ∧
    ((ProbOracleComp.runWith (MAC.signOracle p I k) (forger p v n t j A w) []).bind
      (fun z => MAC.forgeryWins p I k z.2 z.1)) =
    (A.runWith (localOracle p I k v n t j true) w []).bind
      (fun z => MAC.forgeryWins p I k (signed z.2) (candidate n t z.1 z.2)) := by
  constructor
  · apply OracleComp.IsCostBounded.bind (m:=0) (quota p v n t j _ [])
    exact fun _ => .pure _ _
  · unfold forger
    rw [ProbOracleComp.runWith_bind,← show signed []=[] from rfl,simulation,PMF.bind_map]
    simp [ProbOracleComp.runWith_pure,PMF.bind_bind,Function.comp_def,Machine.runWith]

end Foundations.SealedTagOneSignature
