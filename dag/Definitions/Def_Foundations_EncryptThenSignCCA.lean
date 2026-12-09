import Definitions.Def_Foundations_EncryptThenSignIntegrity

/-! # The modified confidentiality game for encrypt-then-sign

Boneh–Shoup Theorem 13.8, pp. 557–558. The CCA wrapper locally signs each
challenge ciphertext and rejects every protected decryption that reuses an
underlying challenge ciphertext. A discrepancy with the original decryption
rule exposes a fresh strong signature on the protected recipient's identity. -/
namespace Foundations.EncryptThenSignCCA
open Cslib EncryptThenSignIntegrity
abbrev Q := (W × W) ⊕ CT ⊕ CrossEnc ⊕ CrossDec
abbrev Reply : Q → Type
  | .inl _ => Option CT
  | .inr (.inl _) => Option W
  | .inr (.inr (.inl _)) => Option CT
  | .inr (.inr (.inr _)) => Option W

abbrev HQ := (W × W) ⊕ (W × W)
abbrev HReply : HQ → Type
  | .inl _ => W
  | .inr _ => Option W

noncomputable def host (K : Keys) (b : Bool) : (q : HQ) → StateT (List W) PMF (HReply q)
  | .inl (m,n),l => if m.length = n.length then
      (K.enc K.pkE (if b then n else m) K.s).eval.map fun c => (c,c::l)
    else PMF.pure ([],l)
  | .inr (c,d),l => PMF.pure ((if d = K.s ∧ c ∈ l then none else K.dec true c d),l)

def allowed (K : Keys) (m n : W) := K.validM m && K.validM n && decide (m.length = n.length)

noncomputable def localEnc (K : Keys) (x : Bool) (y pk m : W) := do
  let c ← K.enc pk m (if x then K.s else K.r)
  let σ ← K.sign x (c,y)
  pure (c,σ)

noncomputable def handler (K : Keys) : (q : Q) → ProbOracleComp HReply (Reply q)
  | .inl (m,n) => if allowed K m n then do
      let c ← ProbOracleComp.query (spec := HReply) (Sum.inl (m,n) : HQ)
      let σ ← ProbOracleComp.sample (K.sign true (c,K.r))
      pure (some (c,σ))
    else pure none
  | .inr (.inl ct) => if K.verify K.pkS (ct.1,K.r) ct.2 then
        ProbOracleComp.query (spec := HReply) (Sum.inr (ct.1,K.s) : HQ) else pure none
  | .inr (.inr (.inl (x,y,pk,m))) => if K.validI y && K.validM m && !(x && decide (y = K.r))
      then some <$> ProbOracleComp.sample (localEnc K x y pk m) else pure none
  | .inr (.inr (.inr (y,x,pk,ct))) => if K.validI x && !(y && decide (x = K.s)) then
      if y then if K.verify pk (ct.1,K.r) ct.2 then
            ProbOracleComp.query (spec := HReply) (Sum.inr (ct.1,x) : HQ) else pure none
      else pure (openCT K false x pk ct)
    else pure none

noncomputable def modified (K : Keys) (b : Bool) : (q : Q) → StateT (List W) PMF (Reply q)
  | .inl (m,n),l => if allowed K m n then
      (encrypt K true K.r K.pkE (if b then n else m)).map fun ct => (some ct,ct.1::l)
    else PMF.pure (none,l)
  | .inr (.inl ct),l => PMF.pure ((if ct.1 ∈ l then none else openCT K true K.s K.pkS ct),l)
  | .inr (.inr (.inl (x,y,pk,m))),l => if K.validI y && K.validM m && !(x && decide (y = K.r)) then
      (encrypt K x y pk m).map fun ct => (some ct,l) else PMF.pure (none,l)
  | .inr (.inr (.inr (y,x,pk,ct))),l => PMF.pure ((if K.validI x && !(y && decide (x = K.s)) then
      openCT K y x pk ct else none),l)

theorem step (K : Keys) (b : Bool) (q : Q) (l : List W) :
    ProbOracleComp.runWith (host K b) (handler K q) l = modified K b q l := by
  rcases q with ⟨m,n⟩ | ct | ⟨x,y,pk,m⟩ | ⟨y,x,pk,ct⟩
  · by_cases ha : allowed K m n
    · have he : m.length = n.length := of_decide_eq_true (Bool.and_eq_true_iff.mp ha).2
      simp [handler,modified,encrypt,ha,he,host,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,
        PMF.bind_map,PMF.map_comp,PMF.map_bind,Function.comp_def]
    · simp [handler,modified,ha,ProbOracleComp.runWith_pure]
  · cases hv : K.verify K.pkS (ct.1,K.r) ct.2 <;> by_cases hh : ct.1 ∈ l <;>
      simp [handler,modified,openCT,hv,hh,host,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure]
  · by_cases ha : K.validI y && K.validM m && !(x && decide (y = K.r)) <;>
      simp only [handler,modified,ha,Bool.false_eq_true,ite_true,ite_false,
        ProbOracleComp.runWith_sample,ProbOracleComp.runWith_map,ProbOracleComp.runWith_pure,
        encrypt,localEnc,ProbComp.eval_bind,ProbComp.eval_pure,PMF.map_bind,PMF.pure_map,
        PMF.map_comp,Function.comp_def,Prod.map_def] <;> simp [PMF.map,Function.comp_def]
  · cases y <;> cases hv : K.verify pk (ct.1,K.r) ct.2 <;> by_cases hx : x = K.s <;>
      cases hI : K.validI x <;> simp_all [handler,modified,openCT,host,
        ProbOracleComp.runWith_pure,ProbOracleComp.runWith_query]

theorem simulation (K : Keys) {α : Type} (A : ProbOracleComp Reply α) (b : Bool) :
    ProbOracleComp.runWith (host K b) (ProbOracleComp.simulate (handler K) A) [] =
    ProbOracleComp.runWith (modified K b) A [] := by
  rw [ProbOracleComp.runWith_simulate]; congr 1; funext q l; exact step K b q l

theorem discrepancy (K : Keys) (ct : CT) (l : List Signed)
    (hd : (if ct ∈ recipientLog K l then none else openCT K true K.s K.pkS ct) ≠
      (if ct.1 ∈ (recipientLog K l).map Prod.fst then none else openCT K true K.s K.pkS ct)) :
    ((ct.1,K.r),ct.2) ∉ l ∧ K.verify K.pkS (ct.1,K.r) ct.2 = true := by
  by_cases hh : ct ∈ recipientLog K l
  · exact False.elim (hd (by simp [hh,List.mem_map_of_mem (f := Prod.fst) hh]))
  · apply extract K ct l hh
    cases hv : openCT K true K.s K.pkS ct <;> simp_all
end Foundations.EncryptThenSignCCA
