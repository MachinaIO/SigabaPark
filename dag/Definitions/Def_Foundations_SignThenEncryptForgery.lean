import Definitions.Def_Foundations_SignThenEncryptDummy
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # Signature forgery in the dummy sign-then-encrypt game

Boneh–Shoup Theorem 13.9. The reduction obtains the sender's signatures
only from a signing oracle. A sender cross-query signs for a different
recipient. Protected queries encrypt the dummy without making any signing
request. At the end the reduction decrypts the adversary's ciphertext and
submits the recovered signature with the protected recipient identity. -/
namespace Foundations.SignThenEncryptForgery
open Cslib SignThenEncryptCCA SignThenEncryptDummy
abbrev SigReply := fun _ : W × W => W

noncomputable def signer (K : Keys) (q : W × W) (l : List (W × W)) :=
  (K.sign true q.1 q.2).eval.map fun s => (s,q::l)

def recorded (K : Keys) (l : List (W × W)) := l.filterMap fun (m,y) => if y=K.receiver then some m else none

noncomputable def wrapSig (K : Keys) (dummy : W → W) : CIQ → ProbOracleComp SigReply (Option W)
  | .inl m => if K.validMsg m then some <$> ProbOracleComp.sample (K.enc K.encPK (m,dummy m) K.sender)
    else pure none
  | .inr (.inl (x,y,pk,m)) => if legalEnc K x y m then do
      let s ← if x then ProbOracleComp.query (spec := SigReply) (m,y)
        else ProbOracleComp.sample (K.sign false m y)
      some <$> ProbOracleComp.sample (K.enc pk (m,s) (if x then K.sender else K.receiver))
    else pure none
  | .inr (.inr (y,x,pk,c)) => pure (if legalDec K y x then
      verified K pk (if y then K.receiver else K.sender) (K.dec y c x) else none)

noncomputable def common (K : Keys) (dummy : W → W) (q : CIQ) (l : List W) :=
  (game K dummy true q []).map fun z => (z.1,l)

theorem signature_step (K : Keys) (dummy : W → W) (q : CIQ) (l : List (W × W)) :
    (ProbOracleComp.runWith (signer K) (wrapSig K dummy q) l).map (fun z => (z.1,recorded K z.2)) =
    common K dummy q (recorded K l) := by
  rcases q with m | ⟨x,y,pk,m⟩ | ⟨y,x,pk,c⟩
  · cases hv : K.validMsg m <;> simp [wrapSig,common,game,payload,hv,ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,PMF.map_comp,Function.comp_def,Prod.map_def]
  · by_cases hv : legalEnc K x y m
    · cases x
      · simp [wrapSig,common,game,direct,hv,localEnc,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_sample,PMF.map_comp,PMF.map_bind,PMF.bind_map,Function.comp_def,Prod.map_def,ProbComp.eval_bind]
      · have hn : y≠K.receiver := by simpa [legalEnc] using (Bool.and_eq_true_iff.mp hv).2
        simp [wrapSig,common,game,direct,hv,localEnc,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
          signer,recorded,hn,ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,PMF.map_comp,
          PMF.map_bind,PMF.bind_map,Function.comp_def,Prod.map_def,ProbComp.eval_bind]
    · simp [wrapSig,common,game,direct,hv,ProbOracleComp.runWith_pure]
  · simp [wrapSig,common,game,direct,ProbOracleComp.runWith_pure]

theorem ciphertext_step (K : Keys) (dummy : W → W) (q : CIQ) (l : List W) :
    (game K dummy true q l).map (fun z => (z.1,([] : List W))) = common K dummy q [] := by
  rcases q with m | ⟨x,y,pk,m⟩ | ⟨y,x,pk,c⟩
  · cases h : K.validMsg m <;> simp [common,game,h,PMF.map_comp,Function.comp_def]
  · by_cases h : legalEnc K x y m <;> simp [common,game,direct,h,PMF.map_comp,Function.comp_def]
  · simp [common,game,direct]

def candidate (K : Keys) (c : W) : Option ((W × W) × W) :=
  (K.dec true c K.sender).map fun (m,s) => ((m,K.receiver),s)

def wins (K : Keys) (l : List (W × W)) (o : Option ((W × W) × W)) :=
  o.any fun ((m,y),s) => decide ((m,y)∉l) && K.verify K.signPK m y s

def projected (K : Keys) (c : W) (ms : List W) :=
  (K.dec true c K.sender).any fun (m,s) => decide (m∉ms) && K.verify K.signPK m K.receiver s

theorem particle (K : Keys) (c : W) (l : List (W × W)) :
    wins K l (candidate K c) = projected K c (recorded K l) := by
  have h (m : W) : m ∈ recorded K l ↔ (m,K.receiver)∈l := by
    simp only [recorded,List.mem_filterMap]
    constructor
    · rintro ⟨⟨a,b⟩,hm,he⟩; split at he <;> simp_all
    · intro hh; exact ⟨(m,K.receiver),hh,by simp⟩
  cases hd : K.dec true c K.sender with
  | none => simp [wins,candidate,projected,hd]
  | some r => rcases r with ⟨m,s⟩; simp [wins,candidate,projected,hd,h]

noncomputable def forge (K : Keys) (dummy : W → W) (A : ProbOracleComp CIReply W) :=
  candidate K <$> ProbOracleComp.simulate (wrapSig K dummy) A

theorem forgery_law (K : Keys) (dummy : W → W) (A : ProbOracleComp CIReply W) :
    (ProbOracleComp.runWith (signer K) (forge K dummy A) []).map (fun z => wins K z.2 z.1) =
    (ProbOracleComp.runWith (game K dummy true) A []).map (fun z => projected K z.1 []) := by
  have hs := ProbOracleComp.runWith_map_state _ _ (recorded K) (signature_step K dummy) A []
  have hc := ProbOracleComp.runWith_map_state _ _ (fun _ : List W => ([] : List W)) (ciphertext_step K dummy) A []
  have he := hs.trans hc.symm
  have hh := congrArg (PMF.map (fun z : W × List W => projected K z.1 z.2)) he
  simpa [forge,ProbOracleComp.runWith_map,ProbOracleComp.runWith_simulate,PMF.map_comp,Function.comp_def,
    Prod.map_def,particle] using hh

theorem dominates (K : Keys) (dummy : W → W) (A : ProbOracleComp CIReply W) :
    ((ProbOracleComp.runWith (game K dummy true) A []).map (fun z => win K z.1 z.2)) true ≤
    ((ProbOracleComp.runWith (signer K) (forge K dummy A) []).map (fun z => wins K z.2 z.1)) true := by
  rw [forgery_law,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply,
    ← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  apply MeasureTheory.OuterMeasure.mono
  rintro ⟨c,l⟩ hw
  change win K c l = true at hw
  change projected K c [] = true
  cases hd : K.dec true c K.sender with
  | none => simp [win,verified,hd] at hw
  | some z => rcases z with ⟨m,s⟩; cases hv : K.verify K.signPK m K.receiver s <;>
      simp_all [win,verified,projected]

/-- The CCA gap is taken after mixing over keys and the state retained from
identity selection. The distinguisher and forger both use the same adaptive
attacker continuation and its initial public state. -/
theorem advantage {State : Type} (setup : PMF (Keys × State)) (dummy : W → W)
    (hw : ∀ z ∈ setup.support, Width z.1 dummy) (A : State → ProbOracleComp CIReply W) :
    let ci := fun b => setup.bind fun (K,s) =>
      (ProbOracleComp.runWith (game K dummy b) (A s) []).map (fun z => win K z.1 z.2)
    let cca := fun b => setup.bind fun (K,s) =>
      (ProbOracleComp.runWith (checkedHost K b) (distinguish K dummy (A s)) []).map Prod.fst
    let sig := setup.bind fun (K,s) =>
      (ProbOracleComp.runWith (signer K) (forge K dummy (A s)) []).map (fun z => wins K z.2 z.1)
    ((ci false) true).toReal ≤ (sig true).toReal + |((cca false) true).toReal-((cca true) true).toReal| := by
  dsimp only
  have eq (b : Bool) : (setup.bind fun (K,s) =>
      (ProbOracleComp.runWith (checkedHost K b) (distinguish K dummy (A s)) []).map Prod.fst) =
      setup.bind fun (K,s) => (ProbOracleComp.runWith (game K dummy b) (A s) []).map
        (fun z => win K z.1 z.2) := by
    apply Probability.PMF.bind_congr_on_support
    rintro ⟨K,s⟩ hz
    exact SignThenEncryptDummy.law K dummy (hw _ hz) (A s) b
  rw [eq false,eq true]
  have hh : (setup.bind fun (K,s) => (ProbOracleComp.runWith (game K dummy true) (A s) []).map
      (fun z => win K z.1 z.2)) true ≤ (setup.bind fun (K,s) =>
      (ProbOracleComp.runWith (signer K) (forge K dummy (A s)) []).map (fun z => wins K z.2 z.1)) true := by
    simp only [PMF.bind_apply]
    exact ENNReal.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left (dominates z.1 dummy (A z.2)) bot_le)
  have ht := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hh
  exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add_left ht _)

end Foundations.SignThenEncryptForgery
