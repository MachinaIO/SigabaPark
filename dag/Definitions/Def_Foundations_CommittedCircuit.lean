import Definitions.Def_Foundations_CommittedCircuitVector
import Definitions.Def_Foundations_ComputationalViews
/-! # From single DDH to computational simulation of nonlinear proofs
Boneh–Shoup §§20.4.1–20.4.3. Each hybrid distinguisher uses a single
ordinary DDH triple. It generates all further real pads from the public
nonce and fresh exponents. The loss is the number of multiplication gates.
-/
namespace Foundations.CommittedCircuit
open Cslib CommittedCircuitVector SigmaAuxiliary SigmaCircuit
variable {q n m : ℕ} [Fact q.Prime] {G V : Type}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V]
  [Fintype G] [DecidableEq G] [DecidableEq V]
variable (g : G)

noncomputable def realPair (v : G) : PMF (G × G) :=
  (Probability.PMF.uniformOfFintype (ZMod q)).map fun a => (a • g,a • v)
noncomputable def randomPair : PMF (G × G) := Probability.PMF.uniformOfFintype _

noncomputable def ddh (ideal : Bool) (D : G → G × G → PMF Bool) :=
  (Probability.PMF.uniformOfFintype (ZMod q)).bind fun b =>
    (if ideal then randomPair else realPair (q:=q) g (b • g)).bind (D (b • g))

def pack (v : G) (pairs : Fin m → G × G) : Aux G m :=
  (v,fun i => (pairs i).1,fun i => (pairs i).2)

noncomputable def test (D : Aux G m → PMF Bool) (i : ℕ) (v : G) (arg : G × G) :=
  TranscriptHybrid.draws (realPair (q:=q) g v) i fun xs =>
    TranscriptHybrid.draws randomPair (m-(i+1)) fun ys =>
      ComputationalViews.fromList m (fun w => D (pack v w)) (xs++arg::ys)

private theorem one_eq (D : Aux G m → PMF Bool) (i : ℕ) (ideal : Bool) :
    ddh (q:=q) g ideal (test (q:=q) g D i) =
    TranscriptHybrid.one (Probability.PMF.uniformOfFintype (ZMod q))
      (fun b => realPair (q:=q) g (b • g)) (fun _ => randomPair)
      (fun b => ComputationalViews.fromList m (fun w => D (pack (b • g) w)))
      (fun b => if ideal then randomPair else realPair (q:=q) g (b • g)) i (m-(i+1)) := by
  unfold ddh TranscriptHybrid.one
  congr 1
  funext b
  dsimp only
  generalize (if ideal then randomPair else realPair (q:=q) g (b • g)) = μ
  let k := fun (xs : List (G × G)) (arg : G × G) =>
    TranscriptHybrid.draws randomPair (m-(i+1)) fun ys =>
      ComputationalViews.fromList m (fun w => D (pack (b • g) w)) (xs++arg::ys)
  change μ.bind (fun arg => TranscriptHybrid.draws _ i (fun xs => k xs arg)) =
    TranscriptHybrid.draws _ i (fun xs => μ.bind (k xs))
  generalize realPair (q:=q) g (b • g) = ν
  generalize m-(i+1) = j at *
  clear_value k
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    simp only [TranscriptHybrid.draws]
    rw [PMF.bind_comm]
    congr 1
    funext a
    exact ih (fun xs z => k (a::xs) z)

private def unzip : (Fin m → G × G) ≃ ((Fin m → G) × (Fin m → G)) :=
  ⟨fun w => (fun i => (w i).1,fun i => (w i).2),fun p i => (p.1 i,p.2 i),fun _ => rfl,fun _ => rfl⟩

private theorem batch_real (hg : Function.Bijective (fun a : ZMod q => a • g)) (D : Aux G m → PMF Bool) :
    ((Probability.PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (Probability.PMF.iid (realPair (q:=q) g (b • g)) m).bind (fun w => D (pack (b • g) w))) =
      (dhPads (q:=q) g).bind D := by
  simp only [realPair,Probability.PMF.iid_map,Probability.PMF.iid_uniformOfFintype,PMF.bind_map,
    dhPads,PMF.bind_bind,Function.comp_def]
  congr 1
  funext b
  let e := Equiv.piCongrRight (fun _ : Fin m => Equiv.ofBijective (fun a : ZMod q => a • g) hg)
  rw [← Probability.PMF.uniformOfFintype_map_equiv e,PMF.bind_map]
  simp only [Function.comp_def,pack]
  congr 1
  funext a
  congr 1
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  change a i • b • g = b • a i • g
  rw [smul_smul,smul_smul,mul_comm]

private theorem batch_random (F : Gates q n m V) (D : Aux G m → PMF Bool) :
    ((Probability.PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (Probability.PMF.iid randomPair m).bind (fun w => D (pack (b • g) w))) =
      (dummyAux g F).bind D := by
  simp only [randomPair,Probability.PMF.iid_uniformOfFintype,dummyAux,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rw [← Probability.PMF.uniformOfFintype_map_equiv (unzip (G:=G) (m:=m))]
  simp only [PMF.bind_map]
  rfl

variable {C : Type} (ι : C ↪ ZMod q)
theorem bound (hg : Function.Bijective (fun a : ZMod q => a • g))
    (x : Assignment q n) (F : Gates q n m V) (hx : Rel x F) (c : C)
    (D : ((Aux G m × Image G V m) × Extended q (n+1) m) → PMF Bool) (δ : ℝ) :
    let P := protocol (V:=V) ι g
    let T := fun a => auxTest (inner ι g) F c D (shift (fun i => x (F.left i) • g) a)
    (∀ i<m, |(ddh (q:=q) g false (test (q:=q) g T i) true).toReal -
      (ddh (q:=q) g true (test (q:=q) g T i) true).toReal| ≤ δ) →
    |((P.view x F c).bind D true).toReal - ((P.sim F c).bind D true).toReal| ≤ m*δ := by
  intro P T h
  obtain ⟨hr,hi⟩ := ddh_reduction ι g hg.1 x F hx c D
  rw [hr,hi,←batch_real g hg,←batch_random g F]
  apply ComputationalViews.tuple_abs
  intro i hlt
  simpa only [one_eq, Bool.false_eq_true, if_false, if_true, ComputationalViews.hop,
    TranscriptHybrid.advantage] using h i hlt
/-- Adaptive first stage of Attack Game 20.4. The private state remains available
to the continuation. The sampler may choose the witness, formula and challenge
jointly. Invalid first-stage outputs can be represented by a separate abort. -/
structure First (q n m : ℕ) [Fact q.Prime] (V C S : Type) [AddCommGroup V] [Module (ZMod q) V] where
  x : Assignment q n
  F : Gates q n m V
  challenge : C
  state : S
  valid : Rel x F

variable {S : Type}
abbrev Transcript (q n m : ℕ) (G V : Type) :=
  (Aux G m × Image G V m) × Extended q (n+1) m

noncomputable def adaptive (first : PMF (First q n m V C S))
    (D : S → Transcript q n m G V → PMF Bool) (ideal : Bool) :=
  first.bind fun a =>
    let P := protocol (V:=V) ι g
    (if ideal then P.sim a.F a.challenge else P.view a.x a.F a.challenge).bind (D a.state)

noncomputable def ctx (D : S → Transcript q n m G V → PMF Bool) (a : First q n m V C S) :=
  fun pads => auxTest (inner ι g) a.F a.challenge (D a.state)
    (shift (fun i => a.x (a.F.left i) • g) pads)

noncomputable def reduction (first : PMF (First q n m V C S))
    (D : S → Transcript q n m G V → PMF Bool) (i : ℕ) (v : G) (pair : G × G) :=
  first.bind fun a => test (q:=q) g (ctx g ι D a) i v pair

theorem adaptive_bridge (hg : Function.Bijective (fun a : ZMod q => a • g))
    (first : PMF (First q n m V C S)) (D : S → Transcript q n m G V → PMF Bool) :
    let U := Probability.PMF.uniformOfFintype (ZMod q)
    let keys := first.bind fun a => U.map (a,·)
    let R := fun k : First q n m V C S × ZMod q => realPair (q:=q) g (k.2 • g)
    let I := fun _ : First q n m V C S × ZMod q => randomPair (G:=G)
    let T := fun (k : First q n m V C S × ZMod q) w => ctx g ι D k.1 (pack (k.2 • g) w)
    (∀ b : Bool, adaptive g ι first D b =
      keys.bind fun k => (Probability.PMF.iid (if b then I k else R k) m).bind (T k)) ∧
    ∀ (i : ℕ) (b : Bool), ddh (q:=q) g b (reduction g ι first D i) =
      TranscriptHybrid.one keys R I (fun k => ComputationalViews.fromList m (T k))
        (fun k => if b then I k else R k) i (m-(i+1)) := by
  intro U keys R I T
  have endpt (b : Bool) : adaptive g ι first D b =
      keys.bind fun k => (Probability.PMF.iid (if b then I k else R k) m).bind (T k) := by
    simp only [adaptive,keys,PMF.bind_bind,PMF.bind_map,Function.comp_def]
    congr 1
    funext a
    have h := ddh_reduction ι g hg.1 a.x a.F a.valid a.challenge (D a.state)
    cases b
    · exact h.1.trans (batch_real g hg (ctx g ι D a)).symm
    · exact h.2.trans (batch_random g a.F (ctx g ι D a)).symm
  refine ⟨endpt,?_⟩
  intro i
  have step (b : Bool) : ddh (q:=q) g b (reduction g ι first D i) =
      TranscriptHybrid.one keys R I (fun k => ComputationalViews.fromList m (T k))
        (fun k => if b then I k else R k) i (m-(i+1)) := by
    have comm : ddh (q:=q) g b (reduction g ι first D i) =
        first.bind fun a => ddh (q:=q) g b (test (q:=q) g (ctx g ι D a) i) := by
      unfold ddh reduction
      conv_rhs => rw [PMF.bind_comm]
      congr 1
      funext v
      exact PMF.bind_comm _ _ _
    rw [comm]
    simp only [one_eq,TranscriptHybrid.one,keys,PMF.bind_bind,PMF.bind_map,Function.comp_def]
    rfl
  exact step

theorem adaptive_bound (hg : Function.Bijective (fun a : ZMod q => a • g))
    (first : PMF (First q n m V C S)) (D : S → Transcript q n m G V → PMF Bool) (δ : ℝ)
    (hs : ∀ i<m, |(ddh (q:=q) g false (reduction g ι first D i) true).toReal -
      (ddh (q:=q) g true (reduction g ι first D i) true).toReal| ≤ δ) :
    |(adaptive g ι first D false true).toReal - (adaptive g ι first D true true).toReal| ≤ m*δ := by
  obtain ⟨endpt,step⟩ := adaptive_bridge g ι hg first D
  rw [endpt false,endpt true]
  apply ComputationalViews.tuple_abs
  intro i hi
  simpa only [step, Bool.false_eq_true,ite_false,ite_true,ComputationalViews.hop,
    TranscriptHybrid.advantage] using hs i hi

/-- Pick one gate uniformly and submit exactly one DDH challenge when the circuit
has at least one gate. Both sides return the same bit for a zero-gate circuit. -/
noncomputable def single (first : PMF (First q n m V C S))
    (D : S → Transcript q n m G V → PMF Bool) (v : G) (pair : G × G) :=
  if hm : m=0 then PMF.pure false else
    letI : NeZero m := ⟨hm⟩
    (Probability.PMF.uniformOfFintype (Fin m)).bind fun i => reduction g ι first D i.val v pair

theorem adaptive_exact (hg : Function.Bijective (fun a : ZMod q => a • g))
    (first : PMF (First q n m V C S)) (D : S → Transcript q n m G V → PMF Bool) :
    let B := single g ι first D
    (adaptive g ι first D false true).toReal - (adaptive g ι first D true true).toReal =
      m*((ddh (q:=q) g false B true).toReal-(ddh (q:=q) g true B true).toReal) := by
  intro B
  let U := Probability.PMF.uniformOfFintype (ZMod q)
  let keys := first.bind fun a => U.map (a,·)
  let R := fun k : First q n m V C S × ZMod q => realPair (q:=q) g (k.2 • g)
  let I := fun _ : First q n m V C S × ZMod q => randomPair (G:=G)
  let T := fun (k : First q n m V C S × ZMod q) w => ctx g ι D k.1 (pack (k.2 • g) w)
  obtain ⟨endpt,step⟩ := adaptive_bridge g ι hg first D
  rw [endpt false,endpt true]
  change ((keys.bind fun k => (Probability.PMF.iid (R k) m).bind (T k)) true).toReal -
    ((keys.bind fun k => (Probability.PMF.iid (I k) m).bind (T k)) true).toReal = _
  have loss := ComputationalViews.exact_loss keys R I m T
  rw [loss]
  by_cases h : m=0
  · simp [h]
  · have hb (b : Bool) : ddh (q:=q) g b B = ComputationalViews.randomHop keys R I m T (fun k => if b then I k else R k) := by
      letI : NeZero m := ⟨h⟩
      have comm : ddh (q:=q) g b B =
          (Probability.PMF.uniformOfFintype (Fin m)).bind fun i => ddh (q:=q) g b (reduction g ι first D i.val) := by
        simp only [B,single,dif_neg h,ddh]
        conv_rhs => rw [PMF.bind_comm]
        congr 1
        funext v
        have he : single g ι first D (v • g) = fun z =>
            (Probability.PMF.uniformOfFintype (Fin m)).bind fun i => reduction g ι first D i.val (v • g) z := by
          funext z
          simp only [single,dif_neg h]
        rw [he]
        exact PMF.bind_comm _ _ _
      rw [comm]
      simp only [ComputationalViews.randomHop,dif_neg h]
      congr 1
      funext i
      exact step i b
    rw [hb false,hb true]
    rfl
section HonestChallenge
variable [Fintype C] [Nonempty C]
abbrev Conversation (q n m : ℕ) (G V C : Type) :=
  (Aux G m × Image G V m) × C × Extended q (n+1) m

noncomputable def challengeStage (first : PMF (First q n m V Unit S)) : PMF (First q n m V C (S × C)) :=
  first.bind fun a => (Probability.PMF.uniformOfFintype C).map fun c =>
    ⟨a.x,a.F,c,(a.state,c),a.valid⟩

def restore (D : S → Conversation q n m G V C → PMF Bool) (s : S × C) (v : Transcript q n m G V) :=
  D s.1 (v.1,s.2,v.2)

noncomputable def experiment (first : PMF (First q n m V Unit S))
    (D : S → Conversation q n m G V C → PMF Bool) (ideal : Bool) :=
  first.bind fun a =>
    let P := protocol (V:=V) ι g
    (if ideal then Crypto.Protocols.SigmaProtocol.simulateConversation P.sim a.F
      else (SigmaIdentification.asSigma P).conversation a.x a.F).bind (D a.state)

theorem experiment_eq (first : PMF (First q n m V Unit S)) (D : S → Conversation q n m G V C → PMF Bool)
    (b : Bool) : experiment g ι first D b = adaptive g ι (challengeStage first) (restore D) b := by
  simp only [experiment,adaptive,challengeStage,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  congr 1
  funext a
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    Crypto.Protocols.SigmaProtocol.conversation_eq_bind_transcript,
    Crypto.Protocols.SigmaProtocol.simulateConversation,Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure,PMF.bind_bind,PMF.pure_bind,restore]
  all_goals rfl

theorem honest_challenge (hg : Function.Bijective (fun a : ZMod q => a • g))
    (first : PMF (First q n m V Unit S)) (D : S → Conversation q n m G V C → PMF Bool) :
    let B := single g ι (challengeStage first) (restore D)
    (experiment g ι first D false true).toReal - (experiment g ι first D true true).toReal =
      m*((ddh (q:=q) g false B true).toReal-(ddh (q:=q) g true B true).toReal) := by
  rw [experiment_eq,experiment_eq]
  exact adaptive_exact g ι hg _ _
end HonestChallenge
end Foundations.CommittedCircuit
