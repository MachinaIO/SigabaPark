import Definitions.Def_Foundations_FORealChallenge
/-! # Trapdoor-free image service for the FO false-positive bound
The service stores the challenge pair and the answers to public coin
queries. It accepts a queried ciphertext exactly when one of these
entries re-encrypts to that ciphertext. No inverse is used by the
service. -/
namespace Foundations.FOPublicImageList
open SigabaNeo Cslib Probability ROM FOFalsePositive FOImageMachineLaw
open scoped ENNReal
variable {M R : Type} [DecidableEq M]
structure Dictionary (M R : Type) [DecidableEq M] where
  entries : List (M × R)
  lookup_mem : ∀ m r,entries.lookup m=some r ↔ (m,r)∈entries

def rep (s : Dictionary M R) (m : M) := s.entries.lookup m

theorem prepend (x : M) (v : R) (l : List (M × R)) (m : M) :
    ((x,v)::l).lookup m=if m=x then some v else l.lookup m := by
  by_cases e : m=x
  · subst m;simp [List.lookup]
  · simp [e,List.lookup,beq_eq_false_iff_ne.mpr e]

def insert (s : Dictionary M R) (m : M) (r : R) (fresh : rep s m=none) : Dictionary M R where
  entries := (m,r)::s.entries
  lookup_mem x y := by
    rw [prepend,List.mem_cons]
    by_cases h : x=m
    · subst x
      have no : (m,y)∉s.entries := by rw [←s.lookup_mem]; exact fun eq => by change s.entries.lookup m=none at fresh; rw [fresh] at eq; contradiction
      simp [no,eq_comm]
    · simp [h,s.lookup_mem]

theorem insert_rep (s : Dictionary M R) (m : M) (r : R) (fresh : rep s m=none) :
    rep (insert s m r fresh)=Function.update (rep s) m (some r) := by
  funext x
  simp [rep,insert,prepend,Function.update_apply]

def singleton (m : M) (r : R) : Dictionary M R :=
  insert ⟨[],by simp⟩ m r rfl

noncomputable def host (coins : PMF R) (E : M → R → Word) (ch : Word)
    (parse : Word → Option M) (encode : R → Word) (q : Fin 2 × Word) (s : Dictionary M R) :=
  match addr parse q with
  | none => PMF.pure ([],s)
  | some (.inr c) => PMF.pure ([decide (c=ch ∨ c∈s.entries.map (fun z : M × R => E z.1 z.2))],s)
  | some (.inl m) =>
    if h : rep s m=none then coins.map fun r => (encode r,insert s m r h)
    else PMF.pure (((rep s m).map encode).getD [],s)

variable [Fintype M] [Finite R]

set_option backward.isDefEq.respectTransparency false in
theorem step (coins : PMF R) (E : M → R → Word) (D : Word → Option M)
    (correct : ∀ m r,D (E m r)=some m) (ch : Word) (parse : Word → Option M) (encode : R → Word)
    (q : Fin 2 × Word) (s : Dictionary M R) :
    (host coins E ch parse encode q s).map (Prod.map id rep)=sim coins E D ch parse encode q (rep s) := by
  cases ha : addr parse q with
  | none => simp [host,sim,ha]
  | some v =>
    cases v with
    | inr c =>
      simp [host,sim,ha,lazy,wire,Prod.map,PMF.pure_map,
        public_test E D ch correct (rep s) s.entries s.lookup_mem c]
    | inl m =>
      cases h : rep s m with
      | none =>
        simp [host,sim,ha,lazy,h,RandomOracle.answer_of_none _ _ _ h,
          PMF.map_comp,Function.comp_def,Prod.map,wire,insert_rep]
      | some r =>
        simp [host,sim,ha,lazy,h,RandomOracle.answer_of_some _ _ _ _ h,PMF.pure_map,Prod.map,wire]

theorem output {α : Type} (coins : PMF R) (E : M → R → Word) (D : Word → Option M)
    (correct : ∀ m r,D (E m r)=some m) (ch : Word) (parse : Word → Option M) (encode : R → Word)
    (P : FORealChallenge.Client α) (x : M) (r : R) :
    (ProbOracleComp.runWith (host coins E ch parse encode) P (singleton x r)).map Prod.fst =
    (ProbOracleComp.runWith (sim coins E D ch parse encode) P (Function.update (fun _ => none) x (some r))).map Prod.fst := by
  have law := ProbOracleComp.runWith_map_state _ _ rep (step coins E D correct ch parse encode) P (singleton x r)
  have eq := congrArg (PMF.map Prod.fst) law
  rw [PMF.map_comp] at eq
  have hs : rep (singleton x r)=Function.update (fun _ => none) x (some r) := insert_rep _ x r rfl
  rw [hs] at eq
  exact eq
/-- Game 0 versus Game 1 for a clocked client: the event observed is a
public query of the hidden message, and the challenger privately asks
the same random oracle when validating a ciphertext. -/
theorem hidden_query (p : ROM.Params) (code : M ↪ Word)
    (fits : ∀ x,(code x).length≤p.maxInput) (E : M → Word → Word) (D : Word → Option M)
    (correct : ∀ m r,D (FORealChallenge.encryption p E m r)=some m)
    (parse : Word → Option M) (x : M) (A : Machine 2) (view : Word → Word)
    (ε : ℝ≥0∞) (spread : ∀ m c,(PMF.uniformOfFintype (FORealChallenge.Bits p)).toOuterMeasure
      {r | FORealChallenge.encryption p E m r=c}≤ε)
    (Q : ℕ) (budget : ∀ c,(A.machine.runOracle A.time (view c)).IsCostBounded (Sum.elim (fun _ => 0) price) Q) :
    let P := fun c => FOQueryEvent.observe (code x) (A.machine.runOracle A.time (view c))
    let μ := PMF.uniformOfFintype (FORealChallenge.Bits p)
    let enc := FORealChallenge.encryption p E
    let ideal := μ.bind fun r => (ProbOracleComp.runWith (host μ enc (enc x r) parse List.ofFn)
      (P (enc x r)) (singleton x r)).map (fun z => z.1.2)
    CloseTo ((FORealChallenge.realGame p code E D parse x P).map Prod.snd) ideal (Q*ε) := by
  intro P μ enc ideal
  have h := (FORealChallenge.false_positive p code fits E D parse x P ε spread Q
    (fun c => FOQueryEvent.budget _ _ Q (budget c))).map Prod.snd
  apply Eq.subst (motive:=fun g => CloseTo _ g (Q*ε)) _ h
  unfold FORealChallenge.simGame
  rw [PMF.map_bind]
  apply congrArg (PMF.bind μ)
  funext r
  have e := congrArg (PMF.map Prod.snd) (output μ enc D correct (enc x r) parse List.ofFn (P (enc x r)) x r)
  simpa only [PMF.map_comp,Function.comp_def] using e.symm
end Foundations.FOPublicImageList
