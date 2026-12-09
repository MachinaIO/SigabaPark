import Definitions.Def_Foundations_SignThenEncryptCCA

/-! # The real-to-dummy ciphertext integrity hop for sign-then-encrypt

Boneh–Shoup Theorem 13.9, p. 560. The PKE distinguisher submits the true
signed payload and an equal-length dummy payload on the protected channel.
It forwards cross-user decryption requests and ends with a decryption request
to test the purported forgery. This last request enforces ciphertext freshness.
The dummy game generates no protected sender signature. -/
namespace Foundations.SignThenEncryptDummy
open Cslib SignThenEncryptCCA
abbrev CIQ := W ⊕ Cross ⊕ Cross
abbrev CIReply := fun _ : CIQ => Option W

noncomputable def payload (K : Keys) (dummy : W → W) (fake : Bool) (m : W) : ProbComp W :=
  if fake then K.enc K.encPK (m,dummy m) K.sender else localEnc K true K.receiver K.encPK m

noncomputable def game (K : Keys) (dummy : W → W) (fake : Bool) : CIQ → StateT (List W) PMF (Option W)
  | .inl m,l => if K.validMsg m then (payload K dummy fake m).eval.map (fun c => (some c,c::l))
    else PMF.pure (none,l)
  | .inr (.inl q),l => direct K fake (.inr (.inr (.inl q))) l
  | .inr (.inr q),l => direct K fake (.inr (.inr (.inr q))) l

noncomputable def wrap (K : Keys) (dummy : W → W) : CIQ → ProbOracleComp Reply (Option W)
  | .inl m => if K.validMsg m then do
      let s ← ProbOracleComp.sample (K.sign true m K.receiver)
      some <$> ProbOracleComp.query (spec := Reply) (Sum.inl ((m,s),(m,dummy m)) : HQ)
    else pure none
  | .inr (.inl q) => handler K (.inr (.inr (.inl q)))
  | .inr (.inr q) => handler K (.inr (.inr (.inr q)))

def Width (K : Keys) (dummy : W → W) :=
  ∀ m s, s ∈ (K.sign true m K.receiver).eval.support → s.length=(dummy m).length

theorem step (K : Keys) (dummy : W → W) (hw : Width K dummy) (b : Bool) (q : CIQ) (l : List W) :
    ProbOracleComp.runWith (checkedHost K b) (wrap K dummy q) l = game K dummy b q l := by
  rcases q with m | q | q
  · cases hm : K.validMsg m
    · simp [wrap,game,hm,ProbOracleComp.runWith_pure]
    · simp only [wrap,game,hm,ite_true,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,
        PMF.bind_map,Function.comp_apply,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query]
      have h (s : W) (hs : s ∈ (K.sign true m K.receiver).eval.support) :
          (SigabaNeo.encodeTuple [m,s]).length = (SigabaNeo.encodeTuple [m,dummy m]).length := by
        simp [SigabaNeo.encodeTuple,hw m s hs]
      cases b
      · simp only [payload,Bool.false_eq_true,ite_false,localEnc,ProbComp.eval_bind,PMF.map_bind]
        apply Probability.PMF.bind_congr_on_support
        intro s hs
        simp [checkedHost,h s hs,host,PMF.map_comp,Function.comp_def,Prod.map_def]
      · simp only [payload,ite_true]
        rw [← PMF.bind_const (K.sign true m K.receiver).eval
          ((K.enc K.encPK (m,dummy m) K.sender).eval.map (fun c => (some c,c::l)))]
        apply Probability.PMF.bind_congr_on_support
        intro s hs
        simp [checkedHost,h s hs,host,PMF.map_comp,Function.comp_def,Prod.map_def]
  · rcases q with ⟨x,idY,pkY,m⟩
    by_cases he : legalEnc K x idY m <;> simpa [wrap,game,handler,he,checkedHost,ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure,apply_ite] using
      SignThenEncryptCCA.step K b (.inr (.inr (.inl (x,idY,pkY,m)))) l
  · rcases q with ⟨y,idX,pkX,c⟩
    have hp := SignThenEncryptCCA.step K b (.inr (.inr (.inr (y,idX,pkX,c)))) l
    by_cases he : legalDec K y idX <;> cases y <;>
      simpa [wrap,game,handler,he,checkedHost,ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure] using
        hp

def win (K : Keys) (c : W) (l : List W) :=
  c ∉ l && (verified K K.signPK K.receiver (K.dec true c K.sender)).isSome

noncomputable def distinguish (K : Keys) (dummy : W → W) (A : ProbOracleComp CIReply W) :
    ProbOracleComp Reply Bool := do
  let c ← ProbOracleComp.simulate (wrap K dummy) A
  let z ← ProbOracleComp.query (spec := Reply) (Sum.inr (c,K.sender) : HQ)
  pure (verified K K.signPK K.receiver z).isSome

theorem law (K : Keys) (dummy : W → W) (hw : Width K dummy) (A : ProbOracleComp CIReply W) (b : Bool) :
    (ProbOracleComp.runWith (checkedHost K b) (distinguish K dummy A) []).map Prod.fst =
    (ProbOracleComp.runWith (game K dummy b) A []).map (fun z => win K z.1 z.2) := by
  have h : ProbOracleComp.runWith (checkedHost K b) (ProbOracleComp.simulate (wrap K dummy) A) [] =
      ProbOracleComp.runWith (game K dummy b) A [] := by
    rw [ProbOracleComp.runWith_simulate]; congr 1; funext q l; exact step K dummy hw b q l
  simp only [distinguish,ProbOracleComp.runWith_bind,h,PMF.map_bind,ProbOracleComp.runWith_query,
    checkedHost,host,ProbOracleComp.runWith_pure,PMF.pure_bind,PMF.pure_map]
  rw [PMF.map]
  congr 1
  funext z
  by_cases hc : z.1∈z.2 <;> simp [win,hc,verified,Function.comp_def]

end Foundations.SignThenEncryptDummy
