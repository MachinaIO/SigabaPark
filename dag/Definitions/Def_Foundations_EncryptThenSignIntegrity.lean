import Definitions.Def_Foundations_SignThenEncryptCCA
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # Encrypt-then-sign ciphertext integrity (Boneh–Shoup Theorem 13.8)

With the identities fixed after key generation, the signature challenger
supplies the sender's signing oracle. The wrapper generates encryption keys
locally. Sender signatures for other recipients carry a different signed
identity. Projecting the signing log to the protected recipient recovers
exactly the ciphertexts issued on the protected encryption channel. -/
namespace Foundations.EncryptThenSignIntegrity
open Cslib
abbrev W := List Bool
abbrev CT := W × W
abbrev Signed := (W × W) × W
abbrev CrossEnc := Bool × W × W × W
abbrev CrossDec := Bool × W × W × CT
abbrev Q := W ⊕ CrossEnc ⊕ CrossDec
abbrev Reply : Q → Type
  | .inl _ => Option CT
  | .inr (.inl _) => Option CT
  | .inr (.inr _) => Option W

structure Keys where
  s : W
  r : W
  pkE : W
  pkS : W
  validI : W → Bool
  validM : W → Bool
  enc : W → W → W → ProbComp W
  dec : Bool → W → W → Option W
  sign : Bool → W × W → ProbComp W
  verify : W → W × W → W → Bool

def recipientLog (K : Keys) (l : List Signed) : List CT :=
  l.filterMap fun ((c,id),σ) => if id = K.r then some (c,σ) else none

noncomputable def signing (K : Keys) (w : W × W) (l : List Signed) :=
  (K.sign true w).eval.map fun σ => (σ,(w,σ)::l)

abbrev SigReply := fun _ : W × W => W

noncomputable def wrapEnc (K : Keys) (x : Bool) (y pk m : W) : ProbOracleComp SigReply CT := do
  let c ← ProbOracleComp.sample (K.enc pk m (if x then K.s else K.r))
  let σ ← if x then ProbOracleComp.query (spec := SigReply) (c,y)
           else ProbOracleComp.sample (K.sign false (c,y))
  pure (c,σ)

noncomputable def encrypt (K : Keys) (x : Bool) (y pk m : W) :=
  (K.enc pk m (if x then K.s else K.r)).eval.bind fun c =>
    (K.sign x (c,y)).eval.map fun σ => (c,σ)

def openCT (K : Keys) (y : Bool) (idX pkX : W) (ct : CT) :=
  if K.verify pkX (ct.1,if y then K.r else K.s) ct.2 then K.dec y ct.1 idX else none

noncomputable def wrapper (K : Keys) : (q : Q) → ProbOracleComp SigReply (Reply q)
  | .inl m => if K.validM m then some <$> wrapEnc K true K.r K.pkE m else pure none
  | .inr (.inl (x,y,pk,m)) => if K.validI y && K.validM m && !(x && decide (y = K.r)) then
      some <$> wrapEnc K x y pk m else pure none
  | .inr (.inr (y,x,pk,ct)) => pure (if K.validI x && !(y && decide (x = K.s)) then
      openCT K y x pk ct else none)

noncomputable def game (K : Keys) : (q : Q) → StateT (List CT) PMF (Reply q)
  | .inl m,l => if K.validM m then (encrypt K true K.r K.pkE m).map fun ct => (some ct,ct::l)
    else PMF.pure (none,l)
  | .inr (.inl (x,y,pk,m)),l => if K.validI y && K.validM m && !(x && decide (y = K.r)) then
      (encrypt K x y pk m).map fun ct => (some ct,l) else PMF.pure (none,l)
  | .inr (.inr (y,x,pk,ct)),l => PMF.pure ((if K.validI x && !(y && decide (x = K.s)) then
      openCT K y x pk ct else none),l)

theorem step (K : Keys) (q : Q) (l : List Signed) :
    (ProbOracleComp.runWith (signing K) (wrapper K q) l).map (fun z => (z.1,recipientLog K z.2)) =
    game K q (recipientLog K l) := by
  rcases q with m | ⟨x,y,pk,m⟩ | ⟨y,x,pk,ct⟩
  · cases he : K.validM m <;> simp [wrapper,game,he,wrapEnc,encrypt,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure,signing,PMF.bind_map,PMF.map_comp,PMF.map_bind,Function.comp_def,
      Prod.map_def,recipientLog]
  · cases x <;> by_cases hi : K.validI y <;> by_cases hm : K.validM m <;> by_cases hy : y = K.r <;>
      simp [wrapper,game,hi,hm,hy,wrapEnc,encrypt,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,
        signing,PMF.bind_map,PMF.map_comp,PMF.map_bind,Function.comp_def,Prod.map_def,recipientLog]
    all_goals cases hr : K.validI K.r <;> simp [hr,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,PMF.bind_map,PMF.map_comp,PMF.map_bind,
      Function.comp_def,Prod.map_def]
  · simp [wrapper,game,ProbOracleComp.runWith_pure]

theorem simulation (K : Keys) {α : Type} (A : ProbOracleComp Reply α) :
    (ProbOracleComp.runWith (signing K) (ProbOracleComp.simulate (wrapper K) A) []).map
      (fun z => (z.1,recipientLog K z.2)) = ProbOracleComp.runWith (game K) A [] := by
  rw [ProbOracleComp.runWith_simulate]
  exact ProbOracleComp.runWith_map_state _ _ (recipientLog K) (step K) A []

theorem extract (K : Keys) (ct : CT) (l : List Signed)
    (fresh : ct ∉ recipientLog K l) (accepted : (openCT K true K.s K.pkS ct).isSome) :
    ((ct.1,K.r),ct.2) ∉ l ∧ K.verify K.pkS (ct.1,K.r) ct.2 = true := by
  refine ⟨?_,?_⟩
  · intro h
    apply fresh
    exact List.mem_filterMap.mpr ⟨_,h,by simp⟩
  · cases hv : K.verify K.pkS (ct.1,K.r) ct.2 <;> simp_all [openCT]
/-- The same ciphertext under a different recipient is a different signed
message. This equivalence accounts for every cross-user signing query. -/
theorem recorded (K : Keys) (ct : CT) (l : List Signed) :
    ct ∈ recipientLog K l ↔ ((ct.1,K.r),ct.2) ∈ l := by
  induction l with
  | nil => simp [recipientLog]
  | cons e es ih =>
    obtain ⟨⟨c,y⟩,σ⟩ := e
    by_cases h : y = K.r
    · subst y
      simp [recipientLog,List.filterMap_cons] at ih ⊢
      grind
    · simp [recipientLog,h,List.filterMap_cons] at ih ⊢
      grind

def candidate (K : Keys) (ct : CT) : Option Signed :=
  if (K.dec true ct.1 K.s).isSome then some ((ct.1,K.r),ct.2) else none

def sigWins (K : Keys) (l : List Signed) (out : Option Signed) : Bool :=
  out.any fun e => decide (e ∉ l) && K.verify K.pkS e.1 e.2

theorem win_eq (K : Keys) (ct : CT) (l : List Signed) :
    sigWins K l (candidate K ct) =
      (decide (ct ∉ recipientLog K l) && (openCT K true K.s K.pkS ct).isSome) := by
  cases hd : K.dec true ct.1 K.s <;> cases hv : K.verify K.pkS (ct.1,K.r) ct.2 <;>
    simp [sigWins,candidate,openCT,hd,hv,recorded]

theorem integrity_law (K : Keys) (A : ProbOracleComp Reply CT) :
    (ProbOracleComp.runWith (signing K) ((candidate K) <$> (ProbOracleComp.simulate (wrapper K) A)) []).map
        (fun z => sigWins K z.2 z.1) =
      (ProbOracleComp.runWith (game K) A []).map
        (fun z => decide (z.1 ∉ z.2) && (openCT K true K.s K.pkS z.1).isSome) := by
  rw [ProbOracleComp.runWith_map,← simulation K A,PMF.map_comp,PMF.map_comp]
  congr 1
  funext z
  exact win_eq K z.1 z.2

end Foundations.EncryptThenSignIntegrity
