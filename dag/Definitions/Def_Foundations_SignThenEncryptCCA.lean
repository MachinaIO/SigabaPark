import Definitions.Def_Foundations_IdentitySigncryption
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! # Sign-then-encrypt confidentiality (Boneh–Shoup, Theorem 13.9)

After identity selection and key generation, the wrapper knows both signing
keys and the sender's decryption key. Its host holds the receiver's decryption
key. The four post-selection signcryption channels include cross-user requests
with attacker-supplied public keys. The LR host records challenge ciphertexts
and rejects their decryption under the challenged sender's associated data. -/
namespace Foundations.SignThenEncryptCCA
open Cslib
abbrev W := List Bool
abbrev Pair := W × W
abbrev Cross := Bool × W × W × W
abbrev Q := Pair ⊕ W ⊕ Cross ⊕ Cross
abbrev HQ := (Pair × Pair) ⊕ Pair
abbrev Reply : HQ → Type
  | .inl _ => W
  | .inr _ => Option Pair

structure Keys where
  sender : W
  receiver : W
  encPK : W
  signPK : W
  validId : W → Bool
  validMsg : W → Bool
  sign : Bool → W → W → ProbComp W
  verify : W → W → W → W → Bool
  enc : W → Pair → W → ProbComp W
  dec : Bool → W → W → Option Pair

def verified (K : Keys) (pk idR : W) (x : Option Pair) : Option W := do
  let (m,σ) ← x
  if K.verify pk m idR σ then some m else none

noncomputable def localEnc (K : Keys) (b : Bool) (idY pkY m : W) := do
  let σ ← K.sign b m idY
  K.enc pkY (m,σ) (if b then K.sender else K.receiver)

def legalEnc (K : Keys) (b : Bool) (idY m : W) :=
  K.validId idY && K.validMsg m && !(b && decide (idY = K.receiver))

def legalDec (K : Keys) (receiver : Bool) (idX : W) :=
  K.validId idX && !(receiver && decide (idX = K.sender))

def allowed (K : Keys) (a b : W) := K.validMsg a && K.validMsg b && decide (a.length = b.length)

noncomputable def host (K : Keys) (b : Bool) : (z : HQ) → StateT (List W) PMF (Reply z)
  | .inl (m₀,m₁),l => (ProbComp.eval (K.enc K.encPK (if b then m₁ else m₀) K.sender)).map
      fun c => (c,c::l)
  | .inr (c,d),l => PMF.pure ((if d = K.sender ∧ c ∈ l then none else K.dec true c d),l)

noncomputable def direct (K : Keys) (b : Bool) : Q → StateT (List W) PMF (Option W)
  | .inl (m₀,m₁),l =>
    if allowed K m₀ m₁ then
      (ProbComp.eval (localEnc K true K.receiver K.encPK (if b then m₁ else m₀))).map
        (fun c => (some c,c::l))
    else PMF.pure (none,l)
  | .inr (.inl c),l => PMF.pure ((if c ∈ l then none else verified K K.signPK K.receiver
        (K.dec true c K.sender)),l)
  | .inr (.inr (.inl (x,idY,pkY,m))),l =>
    if legalEnc K x idY m then (ProbComp.eval (localEnc K x idY pkY m)).map (fun c => (some c,l))
    else PMF.pure (none,l)
  | .inr (.inr (.inr (y,idX,pkX,c))),l =>
    PMF.pure ((if legalDec K y idX then
      verified K pkX (if y then K.receiver else K.sender) (K.dec y c idX) else none),l)

noncomputable def handler (K : Keys) : Q → ProbOracleComp Reply (Option W)
  | .inl (a,b) => if allowed K a b then do
      let s ← ProbOracleComp.sample (K.sign true a K.receiver)
      let t ← ProbOracleComp.sample (K.sign true b K.receiver)
      some <$> ProbOracleComp.query (spec := Reply) (Sum.inl ((a,s),(b,t)) : HQ)
    else pure none
  | .inr (.inl c) => (verified K K.signPK K.receiver) <$> ProbOracleComp.query (spec := Reply) (Sum.inr (c,K.sender) : HQ)
  | .inr (.inr (.inl (x,idY,pkY,m))) => if legalEnc K x idY m then
      some <$> ProbOracleComp.sample (localEnc K x idY pkY m) else pure none
  | .inr (.inr (.inr (y,idX,pkX,c))) => if legalDec K y idX then
      if y then verified K pkX K.receiver <$> ProbOracleComp.query (spec := Reply) (Sum.inr (c,idX) : HQ)
      else pure (verified K pkX K.sender (K.dec false c idX))
    else pure none

/-- When equal-length payloads have equal-length signatures, every LR pair
issued by the wrapper satisfies the associated-data PKE game length check. -/
theorem lr_lengths (K : Keys) (a b s t : W) (hab : allowed K a b)
    (hs : s ∈ (K.sign true a K.receiver).eval.support) (ht : t ∈ (K.sign true b K.receiver).eval.support)
    (width : ∀ (m n u v : W), m.length = n.length →
      u ∈ (K.sign true m K.receiver).eval.support →
      v ∈ (K.sign true n K.receiver).eval.support → u.length = v.length) :
    (SigabaNeo.encodeTuple [a,s]).length = (SigabaNeo.encodeTuple [b,t]).length := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp hab).2
  have hst := width _ _ _ _ h hs ht
  simp [SigabaNeo.encodeTuple, h, hst]

theorem step (K : Keys) (b : Bool) (q : Q) (l : List W) :
    ProbOracleComp.runWith (host K b) (handler K q) l = direct K b q l := by
  rcases q with ⟨a,c⟩ | ct | ⟨x,idY,pkY,m⟩ | ⟨y,idX,pkX,c⟩
  · by_cases he : allowed K a c
    · cases b <;> simp [handler,direct,he,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample,host,localEnc,ProbComp.eval_bind,
        PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,Prod.map_def]
      · apply Probability.PMF.bind_congr_on_support
        intro sa _
        exact PMF.bind_const (K.sign true c K.receiver).eval
          ((K.enc K.encPK (a,sa) K.sender).eval.map (fun ct => (some ct,ct::l)))
      · exact PMF.bind_const (K.sign true a K.receiver).eval
          ((K.sign true c K.receiver).eval.bind fun sc =>
            (K.enc K.encPK (c,sc) K.sender).eval.map (fun ct => (some ct,ct::l)))
    · simp [handler,direct,he,ProbOracleComp.runWith_pure]
  · by_cases h : ct ∈ l <;> simp [handler,direct,ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query,host,h,verified,Prod.map_def]
  · by_cases he : legalEnc K x idY m <;> simp [handler,direct,he,ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,PMF.map_comp,Function.comp_def,Prod.map_def]
  · cases y <;> by_cases hx : idX = K.sender <;> by_cases hi : K.validId idX <;>
      simp [handler,direct,legalDec,hi,hx,ProbOracleComp.runWith_pure,ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query,host,Prod.map_def]

    all_goals cases hz : K.validId K.sender <;> simp [hz,ProbOracleComp.runWith_pure]

theorem simulation (K : Keys) {α : Type} (A : ProbOracleComp (fun _ : Q => Option W) α)
    (b : Bool) (l : List W) :
    ProbOracleComp.runWith (host K b) (ProbOracleComp.simulate (handler K) A) l =
    ProbOracleComp.runWith (direct K b) A l := by
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext q st
  exact step K b q st

/-- The LR-PKE challenger rejects unequal-length plaintext encodings. -/
noncomputable def checkedHost (K : Keys) (b : Bool) : (z : HQ) → StateT (List W) PMF (Reply z)
  | .inl (x,y),l => if (SigabaNeo.encodeTuple [x.1,x.2]).length =
        (SigabaNeo.encodeTuple [y.1,y.2]).length then host K b (.inl (x,y)) l
      else PMF.pure ([],l)
  | .inr d,l => host K b (.inr d) l

theorem checked_simulation (K : Keys) {α : Type} (A : ProbOracleComp (fun _ : Q => Option W) α)
    (b : Bool) (l : List W) (width : ∀ (m n u v : W), m.length = n.length →
      u ∈ (K.sign true m K.receiver).eval.support →
      v ∈ (K.sign true n K.receiver).eval.support → u.length = v.length) :
    ProbOracleComp.runWith (checkedHost K b) (ProbOracleComp.simulate (handler K) A) l =
    ProbOracleComp.runWith (direct K b) A l := by
  rw [← simulation K A b l,ProbOracleComp.runWith_simulate,ProbOracleComp.runWith_simulate]
  congr 1
  funext q st
  rcases q with ⟨m,n⟩ | c | ⟨x,idY,pkY,m⟩ | ⟨y,idX,pkX,c⟩
  · by_cases h : allowed K m n
    · simp only [handler,h,ite_true,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,
        Function.comp_apply,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query]
      apply Probability.PMF.bind_congr_on_support
      intro u hu
      apply Probability.PMF.bind_congr_on_support
      intro v hv
      simp only [Function.comp_apply,checkedHost,lr_lengths K m n u v h hu hv width,ite_true]
    · simp [handler,h,ProbOracleComp.runWith_pure]
  · simp [handler,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,checkedHost]
  · by_cases he : legalEnc K x idY m <;> simp [handler,he,ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample]
  · by_cases he : legalDec K y idX <;> cases y <;> simp [handler,he,
      ProbOracleComp.runWith_pure,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,checkedHost]

end Foundations.SignThenEncryptCCA
