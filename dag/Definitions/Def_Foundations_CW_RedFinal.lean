import Definitions.Def_Foundations_CW_RedSpec

/-!
# The PRF adversary of Theorem 7.9 (Carter–Wegman) as an explicit machine

Boneh–Shoup (v0.6), Theorem 7.9 (p. 270), the PRF adversary `B_F` of a MAC adversary `A`: draw
`k₁`, answer each signing query `m` with `(r, H(k₁, m) + f(r))`, `r ←R {0,1}^n`, record the signed
pairs, and output `1` iff `A`'s forgery `(m, (r, v))` is new and `v = H(k₁, m) + f(r)` (one more
query of `f`). This file builds it as

  `machB A = fwdMachine Hf_E (fetch (relay spec (fwdMachine Hf_S A [] Q_S L_S) pw_MAC m')) [] Q_E L_E`:

* the **inner layer** `L1 A = fwdMachine Hf_S A …` (`Def_Foundations_InlineForward`) answers `A`'s
  signing queries by the signing routine (`Def_Foundations_CW_RedSign`): `r ←R {0,1}^n`, query
  the evaluation channel with `r ++ m`, answer `r ++ v`;
* the **relay** (`Def_Foundations_InlineRelay`, specification `spec` of
  `Def_Foundations_CW_RedSpec`) runs `L1 A` on the MAC's parameter word, records the evaluation
  queries and the output, and checks the forgery with one more evaluation query;
* `fetch` (`Def_Foundations_ElGamal_Fetch`) first queries a new channel, whose routine draws `k₁`
  (`fetchP`), then runs the relay;
* the **outer layer** answers evaluation queries `r ++ m` by `H(k₁, m) + f(r)`, querying `f` at
  `r` (the evaluation routine, `Def_Foundations_CW_RedEval`).

**`reductionLaw_machB`**: `machB A` has the law `CarterWegman.ReductionLaw`: against every
deterministic `g : {0,1}^n → {0,1}^m'`, it outputs `[1]` with the probability that `A` wins Attack
Game 6.1 against the Carter–Wegman MAC of `g`. The inner layer and the challenger of the game are
related by a map of states (signed pairs ↦ history of evaluation queries, `runWith_stateMap`), and
the finisher's verdict is the game's (`fin_eq_wins`), using that a signed pair of a deterministic
`H` is determined by its message and randomizer.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.CWR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.Relay

section Machines

variable (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig)

/-! ### The inner layer -/

/-- The signing routine as a forwarding routine. -/
noncomputable def HfS : Fin 1 → FwdRoutine (42 + mTapes M0 + 3) 1 := fun _ =>
  fwdF (sgMain pM pF) (tsgMain pM pF)

/-- The bound of the inner answers. -/
def LS : ℕ := pF.inLen + pF.outLen + 1

/-- **The inner layer.** -/
noncomputable def L1 (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (HfS pM pF) A [] (tsgMain pM pF) (LS pF)

/-- The joint oracle of the inner layer. -/
noncomputable def OjS {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    Fin 1 × List Bool → StateT (Unit × τ) PMF (List Bool) := fun qq st => ojS pM pF O' qq.2 st.2

theorem runWith_L1 {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (A : Machine 1)
    (x : List Bool) (t : τ) :
    (L1 pM pF A).runWith O' x t = (A.runWith (OjS pM pF O') x ((), t)).map fun r => (r.1, r.2.2) := by
  unfold L1
  refine InlineFwd.runWith_fwdMachine (HfS pM pF) A [] _ _ O' (fun _ => []) (fun _ => True)
    (OjS pM pF O') (fun o => by simp [HfS, fwdF]) ?_ ?_ () trivial rfl x t
  · intro o b s _ _
    rw [layout_G (Mc := M0)]
    simp only [layout_G (Mc := M0)]
    have h := fwdRuns_of_sruns O' _ _ (sruns_sgMain pM pF) _ ⟨b, rfl⟩
    have e1 : (fun u => ProbOracleComp.runWith O' (Fsg pM pF (G M0 b (lv [] []))) u) =
        fun t => (OjS pM pF O' (o, b) (s, t)).map fun r => (G M0 b (lv r.1 []), r.2.2) := by
      funext t
      rw [law_sgMain]
      rfl
    rw [e1] at h
    simpa [HfS] using h
  · intro o b s t _ _ r hr
    refine ⟨trivial, ?_⟩
    simp only [OjS, ojS, PMF.mem_support_bind_iff] at hr
    obtain ⟨rr, hrr, hr⟩ := hr
    have hl := BitString.length_of_mem_support_uniformList hrr
    split_ifs at hr
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      simp only [List.length_append, LS]
      have := List.length_take_le pF.outLen a.1
      omega
    · rw [PMF.mem_support_pure_iff] at hr; subst hr; simp

/-! ### The relay -/

/-- The input of the MAC adversary. -/
def w0M : List Bool := MAC.paramsWord pM

/-- **The relay around the inner layer.** -/
noncomputable def Rl (A : Machine 1) : Machine 1 :=
  relay (spec pM pF) (L1 pM pF A) (w0M pM) pF.outLen

/-! ### The outer layer -/

/-- The routines of the outer layer: evaluation (`0`) and the key fetch (`1`). -/
noncomputable def HfE : Fin 2 → FwdRoutine (42 + mTapes (Hm hImpl) + 3) 1 := fun o =>
  if o = 0 then fwdF (evMain pM pF hashKeyLen eps hImpl) (tevMain pM pF hashKeyLen eps hImpl)
  else fwdF (fetchR (Hm hImpl) hashKeyLen []) (tF hashKeyLen [])

/-- The joint oracle of the outer layer. -/
noncomputable def OjE {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (Option (List Bool) × τ) PMF (List Bool) := fun qq st =>
  if qq.1 = 0 then ojE pM pF hashKeyLen eps hImpl O' qq.2 st.1 st.2
  else oj1 hashKeyLen [] st.1 st.2

/-- The bound of the outer answers. -/
def LE : ℕ := pF.outLen + 1

/-- The bound of the outer clocks. -/
noncomputable def QE : ℕ := tevMain pM pF hashKeyLen eps hImpl + tF hashKeyLen []

/-- **The PRF adversary `B_F` of Theorem 7.9.** -/
noncomputable def machB (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (HfE pM pF hashKeyLen eps hImpl) (Fetch.fetch (Rl pM pF A)) []
    (QE pM pF hashKeyLen eps hImpl) (LE pF)

theorem ojE_le {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : List Bool)
    (ko : Option (List Bool)) (u : τ) :
    ∀ r ∈ (ojE pM pF hashKeyLen eps hImpl O' q ko u).support,
      r.1.length ≤ pF.outLen ∧ r.2.1 = ko := by
  intro r hr
  rcases ko with _ | k
  · simp only [ojE, PMF.mem_support_pure_iff] at hr; subst hr; simp
  · simp only [ojE, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨w, -, a, -, rfl⟩ := hr
    exact ⟨by simp [CarterWegman.length_addTag], rfl⟩

theorem runWith_machB {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (A : Machine 1) (x : List Bool) (t : τ) :
    (machB pM pF hashKeyLen eps hImpl A).runWith O' x t =
      ((Fetch.fetch (Rl pM pF A)).runWith (OjE pM pF hashKeyLen eps hImpl O') x (none, t)).map
        fun r => (r.1, r.2.2) := by
  unfold machB
  refine InlineFwd.runWith_fwdMachine (HfE pM pF hashKeyLen eps hImpl) _ [] _ _ O' encS
    (InvK hashKeyLen) (OjE pM pF hashKeyLen eps hImpl O') (fun o => ?_) ?_ ?_ none
    (fun _ h => by cases h) rfl x t
  · unfold HfE QE; split_ifs <;> simp [fwdF]
  · intro o b s _ hs
    rw [layout_G (Mc := Hm hImpl)]
    simp only [layout_G (Mc := Hm hImpl)]
    by_cases ho : o = 0
    · subst ho
      have h := fwdRuns_of_sruns O' _ _ (sruns_evMain pM pF hashKeyLen eps hImpl) _ ⟨b, s, hs, rfl⟩
      have e1 : (fun u => ProbOracleComp.runWith O'
          (Fev pM pF hashKeyLen eps hImpl (G (Hm hImpl) b (lv [] (encS s)))) u) =
          fun t => (OjE pM pF hashKeyLen eps hImpl O' (0, b) (s, t)).map
            fun r => (G (Hm hImpl) b (lv r.1 (encS r.2.1)), r.2.2) := by
        funext t
        exact law_evMain pM pF hashKeyLen eps hImpl O' b s hs t
      rw [e1] at h
      simpa [HfE] using h
    · have h := fwdRuns_of_sruns O' _ _ (srF (Hm hImpl) hashKeyLen []) _ ⟨b, s, hs, rfl⟩
      have e1 : (fun u => ProbOracleComp.runWith O' (ProbOracleComp.sample
          ((embedF (eW (Hm hImpl)) (G (Hm hImpl) b (lv [] (encS s)))) <$>
          Prog.denote (fetchP hashKeyLen [])
            (fun i => G (Hm hImpl) b (lv [] (encS s)) (eW (Hm hImpl) i)))) u) =
          fun t => (OjE pM pF hashKeyLen eps hImpl O' (o, b) (s, t)).map
            fun r => (G (Hm hImpl) b (lv r.1 (encS r.2.1)), r.2.2) := by
        funext t
        rw [law_fetch _ _ _ O' b s hs t]
        simp [OjE, ho]
      rw [e1] at h
      simpa [HfE, ho] using h
  · intro o b s t _ hs r hr
    unfold LE
    by_cases ho : o = 0
    · simp only [OjE, ho, if_true] at hr
      obtain ⟨h1, h2⟩ := ojE_le pM pF hashKeyLen eps hImpl O' b s t r hr
      exact ⟨h2 ▸ hs, by omega⟩
    · simp only [OjE, ho, if_false] at hr
      rcases s with _ | k
      · simp only [oj1, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨k, hk, rfl⟩ := hr
        exact ⟨fun k' h => by cases h; exact BitString.length_of_mem_support_uniformList hk,
          by simp⟩
      · simp only [oj1, PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨hs, by simp⟩

end Machines

/-! ### The finisher's verdict -/

section Verdict

variable (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig)

/-- The history of evaluation queries of a list of signed pairs. -/
def histOf (S : List (List Bool × List Bool)) : List (Fin 1 × List Bool) :=
  S.map fun e => ((0 : Fin 1), e.2.take pF.inLen ++ e.1)

theorem parseF_some {o m t : List Bool} (h : parseF pM pF o = some (m, t)) :
    decodeArgs 2 o = some [m, t] ∧ MAC.IsMsg pM m ∧ t.length = pF.inLen + pF.outLen := by
  unfold parseF at h
  split at h
  · rename_i m' t' hd
    split_ifs at h with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hd, hc⟩
  · simp at h

theorem chk_eval (o : List Bool) (H : Finset (WordLe (LqE pM pF))) :
    chk pM pF ((spec pM pF).ouRun o, H) =
      match parseF pM pF o with
      | none => none
      | some (m, t) => if ∃ w ∈ H, w.1 = t.take pF.inLen ++ m then none
          else some (t.take pF.inLen ++ m, t.drop pF.inLen) := by
  rcases hp : parseF pM pF o with _ | ⟨m, t⟩
  · rw [ouRun_spec]
    split_ifs with hl
    · unfold chk; simp only; rw [hp]
    · rfl
  · obtain ⟨hd, hm, ht⟩ := parseF_some pM pF hp
    have ho := (EtM.decodeArgs_some hd).2
    have hl : o.length ≤ Lo pM pF := by
      rw [← ho, len_pair, ht]
      have := length_msg_le pM hm
      unfold Lo; omega
    rw [ouRun_spec, dif_pos hl]
    unfold chk; simp only; rw [hp]

/-- The PRF challenger's state never changes and its answers are short. -/
theorem evalOracle_spec (g : List Bool → PMF (List Bool))
    (hg : PRFMAC.DetFun pF.inLen pF.outLen g) (q : Fin 1 × List Bool) (u : Unit) :
    ∀ r ∈ (PRF.evalOracle pF.inLen g q u).support, r.1.length ≤ pF.outLen := by
  intro r hr
  unfold PRF.evalOracle at hr
  split_ifs at hr with hq
  · obtain ⟨y, hy, hg'⟩ := hg q.2 hq
    rw [hg', PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr; simp [hy]
  · rw [PMF.mem_support_pure_iff] at hr; subst hr; simp

/-- The evaluation channel seen by the relay. -/
noncomputable def ORf (O' : Fin 1 × List Bool → StateT Unit PMF (List Bool)) :
    Fin 1 × List Bool → StateT (Option (List Bool) × Unit) PMF (List Bool) := fun q st =>
  ojE pM pF hashKeyLen eps hImpl O' q.2 st.1 st.2

theorem ORf_state (O' : Fin 1 × List Bool → StateT Unit PMF (List Bool)) (q : Fin 1 × List Bool)
    (s : Option (List Bool) × Unit) :
    ∀ r ∈ (ORf pM pF hashKeyLen eps hImpl O' q s).support, r.1.length ≤ pF.outLen ∧ r.2 = s := by
  intro r hr
  obtain ⟨h1, h2⟩ := ojE_le pM pF hashKeyLen eps hImpl O' q.2 s.1 s.2 r hr
  exact ⟨h1, Prod.ext h2 (Subsingleton.elim _ _)⟩

/-- The finisher's law without the flush. -/
noncomputable def Fz (O' : Fin 1 × List Bool → StateT Unit PMF (List Bool))
    (μ : (spec pM pF).Ou × (spec pM pF).Hs) (s : Option (List Bool) × Unit) :
    PMF (List Bool × (Option (List Bool) × Unit)) :=
  (ORf pM pF hashKeyLen eps hImpl O' ((spec pM pF).ch, (spec pM pF).qWord μ) s).map fun r2 =>
    ((spec pM pF).oWord ((spec pM pF).anRun ((spec pM pF).anInit μ) r2.1), r2.2)

/-- **The relay's law** against the evaluation channel. -/
theorem runWith_Rl (O' : Fin 1 × List Bool → StateT Unit PMF (List Bool)) (A : Machine 1)
    (x : List Bool) (s : Option (List Bool) × Unit) :
    (Rl pM pF A).runWith (ORf pM pF hashKeyLen eps hImpl O') x s =
      ((L1 pM pF A).runWith (histO (ORf pM pF hashKeyLen eps hImpl O')) (w0M pM) (s, [])).bind
        fun r => Fz pM pF hashKeyLen eps hImpl O' ((spec pM pF).ouRun r.1,
          (spec pM pF).hsRun r.2.2) r.2.1 := by
  refine runWith_relay_of_flush (spec pM pF) (ORf pM pF hashKeyLen eps hImpl O') (L1 pM pF A)
    (w0M pM) pF.outLen (fun q s r hr => (ORf_state pM pF hashKeyLen eps hImpl O' q s r hr).1)
    (Fz pM pF hashKeyLen eps hImpl O') (fun μf b s => ?_) x s
  unfold finLaw Fz
  rw [Probability.PMF.bind_congr_on_support _ _ (fun _ =>
    (ORf pM pF hashKeyLen eps hImpl O' ((spec pM pF).ch, (spec pM pF).qWord μf) s).map fun r2 =>
      ((spec pM pF).oWord ((spec pM pF).anRun ((spec pM pF).anInit μf) r2.1), r2.2))
    (fun r1 hr1 => by rw [(ORf_state pM pF hashKeyLen eps hImpl O' _ s r1 hr1).2]),
    PMF.bind_const]

theorem pure_inj {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have := congrArg (fun p : PMF α => p.support) h
  simpa using this

theorem hk_eq (k m : List Bool) :
    CarterWegman.hashK (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl k m =
      ((Hm hImpl).run (encodeTuple [pwH pM pF hashKeyLen eps, k, m])).map StreamCipher.dec1 :=
  Glue.out1_eq_map hImpl UHF.Alg.hash rfl _ [k, m]

theorem hdet (X : List Bool) : ∃ w, (Hm hImpl).run X = PMF.pure w :=
  run_pure_of_det _ (hImpl.deterministic UHF.Alg.hash rfl) X

/-- The invariant of the signed pairs against a deterministic `g` and the key `k`. -/
def InvSg (g : List Bool → PMF (List Bool)) (k : List Bool) (S : List (List Bool × List Bool)) :
    Prop :=
  ∀ e ∈ S, MAC.IsMsg pM e.1 ∧ ∃ r y w, r.length = pF.inLen ∧ y.length = pF.outLen ∧
    g r = PMF.pure y ∧ (Hm hImpl).run (encodeTuple [pwH pM pF hashKeyLen eps, k, e.1]) = PMF.pure w ∧
    e.2 = r ++ CarterWegman.addTag pF.outLen (StreamCipher.dec1 w) y

theorem Cq_short {x : List Bool} (hx : x.length ≤ LqE pM pF) : Cq pM pF x = x :=
  List.take_of_length_le (by omega)

theorem ojE_eval (g : List Bool → PMF (List Bool)) (k r m y : List Bool) (hr : r.length = pF.inLen)
    (hm : m.length ≤ maxL pM.msgLens) (hy : g r = PMF.pure y) (hyl : y.length = pF.outLen) :
    ojE pM pF hashKeyLen eps hImpl (PRF.evalOracle pF.inLen g) (r ++ m) (some k) () =
      ((Hm hImpl).run (encodeTuple [pwH pM pF hashKeyLen eps, k, m])).map fun w =>
        (CarterWegman.addTag pF.outLen (StreamCipher.dec1 w) y, (some k, ())) := by
  have hC : Cq pM pF (r ++ m) = r ++ m := Cq_short pM pF (by simp [LqE]; omega)
  simp only [ojE, hC, List.take_left' hr, List.drop_left' hr, PRF.evalOracle, hr, if_true, hy,
    PMF.pure_map, List.take_of_length_le (le_of_eq hyl)]
  rw [← PMF.bind_pure_comp]
  rfl

/-- **The finisher's verdict is the game's.** -/
theorem fin_eq_wins (g : List Bool → PMF (List Bool)) (hg : PRFMAC.DetFun pF.inLen pF.outLen g)
    (k : List Bool) (S : List (List Bool × List Bool)) (hS : InvSg pM pF hashKeyLen eps hImpl g k S)
    (out : List Bool) :
    (Fz pM pF hashKeyLen eps hImpl (PRF.evalOracle pF.inLen g)
        ((spec pM pF).ouRun out, (spec pM pF).hsRun (histOf pF S)) (some k, ())).map
        (fun x => decide (x.1 = [true])) =
      PRFMAC.winsWith pM (CarterWegman.accWith pF.inLen pF.outLen
        (CarterWegman.hashK (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl k) g) S out := by
  set μ := ((spec pM pF).ouRun out, (spec pM pF).hsRun (histOf pF S)) with hμ
  have hO : ∀ y, oW pF ((spec pM pF).anRun (anI pM pF μ) y) =
      match chk pM pF μ with
      | some (_, v) => if v.length ≤ pF.outLen ∧ y = v then [true] else [false]
      | none => [false] := fun y => oW_anRun pM pF μ y
  have hq : (spec pM pF).qWord μ = qW pM pF μ := rfl
  unfold Fz
  rw [PMF.map_comp, hq]
  simp only [Function.comp_def, hO]
  have hce := chk_eval pM pF out ((spec pM pF).hsRun (histOf pF S))
  rw [← hμ] at hce
  have hhist : ∀ q ∈ histOf pF S, q.2.length ≤ LqE pM pF := by
    intro q hq
    simp only [histOf, List.mem_map] at hq
    obtain ⟨e, he, rfl⟩ := hq
    obtain ⟨hm, r, y, w, hr, -, -, -, he2⟩ := hS e he
    have := length_msg_le pM hm
    simp only [List.length_append, List.length_take]
    unfold LqE; omega
  rcases hp : parseF pM pF out with _ | ⟨m, t⟩
  · -- not a candidate forgery
    rw [hp] at hce
    have hqw : qW pM pF μ = [] := by unfold qW; rw [hce]
    simp only [hce]
    rw [show (fun x : List Bool × (Option (List Bool) × Unit) => decide ([false] = [true])) =
      Function.const _ false from rfl, PMF.map_const]
    unfold PRFMAC.winsWith
    split
    · rename_i m t hd
      split_ifs with hc
      · unfold CarterWegman.accWith
        rw [if_neg]
        intro hl
        unfold parseF at hp
        rw [hd] at hp
        simp only at hp
        rw [if_pos ⟨hc.1, hl⟩] at hp
        simp at hp
      · rfl
    · rfl
  · obtain ⟨hd, hm, ht⟩ := parseF_some pM pF hp
    rw [hp] at hce
    simp only at hce
    have hmem := hsRun_mem pM pF (t.take pF.inLen ++ m) (histOf pF S) hhist
    have htl : (t.take pF.inLen).length = pF.inLen := by rw [List.length_take]; omega
    obtain ⟨y0, hy0, hgy⟩ := hg _ htl
    obtain ⟨w0, hw0⟩ := hdet hImpl (encodeTuple [pwH pM pF hashKeyLen eps, k, m])
    have hacc : CarterWegman.accWith pF.inLen pF.outLen
        (CarterWegman.hashK (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl k) g m t =
        PMF.pure (decide (CarterWegman.addTag pF.outLen (StreamCipher.dec1 w0) y0 =
          t.drop pF.inLen)) := by
      unfold CarterWegman.accWith
      rw [if_pos ht, hk_eq, hw0, hgy]
      simp
    unfold PRFMAC.winsWith
    rw [hd]
    simp only
    by_cases hf : ∃ w ∈ (spec pM pF).hsRun (histOf pF S), w.1 = t.take pF.inLen ++ m
    · -- `r ++ m` was queried: no new valid forgery
      rw [if_pos hf] at hce
      simp only [hce]
      rw [show (fun x : List Bool × (Option (List Bool) × Unit) => decide ([false] = [true])) =
        Function.const _ false from rfl, PMF.map_const]
      split_ifs with hc
      · rw [hacc]
        congr 1
        obtain ⟨q, hq, hqx⟩ := hmem.mp hf
        simp only [histOf, List.mem_map] at hq
        obtain ⟨e, he, rfl⟩ := hq
        obtain ⟨-, r, y, w, hr, hyl, hgr, hw, he2⟩ := hS e he
        have hte : (e.2.take pF.inLen).length = pF.inLen := by rw [he2]; simp [hr]
        obtain ⟨h1, h2⟩ := List.append_inj hqx (by rw [hte, htl])
        rw [he2, List.take_left' hr] at h1
        subst h1
        rw [hgr] at hgy
        obtain rfl := (pure_inj hgy)
        rw [h2] at hw
        rw [hw] at hw0
        obtain rfl := pure_inj hw0
        symm
        rw [decide_eq_false_iff_not]
        intro hv
        apply hc.2
        have : t = e.2 := by
          rw [← List.take_append_drop pF.inLen t, he2, ← hv]
        rw [this, ← h2]
        exact he
      · rfl
    · -- a new candidate forgery: one evaluation query
      rw [if_neg hf] at hce
      have hnew : (m, t) ∉ S := by
        intro hmt
        apply hf
        exact hmem.mpr ⟨_, List.mem_map.mpr ⟨(m, t), hmt, rfl⟩, rfl⟩
      rw [if_pos ⟨hm, hnew⟩, hacc]
      have hqw : qW pM pF μ = t.take pF.inLen ++ m := by unfold qW; rw [hce]
      rw [hqw]
      simp only [hce]
      show (PMF.map _ (ojE pM pF hashKeyLen eps hImpl (PRF.evalOracle pF.inLen g)
        (t.take pF.inLen ++ m) (some k) ())) = _
      rw [ojE_eval pM pF hashKeyLen eps hImpl g k _ m y0 htl (length_msg_le pM hm) hgy hy0, hw0,
        PMF.pure_map, PMF.pure_map]
      congr 1
      have hdl : (t.drop pF.inLen).length = pF.outLen := by rw [List.length_drop]; omega
      simp [hdl, eq_comm]

/-! ### The inner layer against the game's challenger -/

/-- The game's challenger with the key `k`. -/
noncomputable def gameO (g : List Bool → PMF (List Bool)) (k : List Bool) :
    Fin 1 × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
  PRFMAC.gameOracle pM (CarterWegman.signWith pF.inLen pF.outLen
    (CarterWegman.hashK (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl k) g)

/-- The joint state of the inner layer for the signed pairs `S`. -/
def fS (k : List Bool) (S : List (List Bool × List Bool)) :
    Unit × ((Option (List Bool) × Unit) × List (Fin 1 × List Bool)) :=
  ((), ((some k, ()), histOf pF S))

theorem okM_iff (q : List Bool) : okM pM q = decide (MAC.IsMsg pM q) := rfl

theorem signWith_eval (g : List Bool → PMF (List Bool)) (hg : PRFMAC.DetFun pF.inLen pF.outLen g)
    (k q : List Bool) (w : List Bool)
    (hw : (Hm hImpl).run (encodeTuple [pwH pM pF hashKeyLen eps, k, q]) = PMF.pure w) :
    CarterWegman.signWith pF.inLen pF.outLen
      (CarterWegman.hashK (CarterWegman.dufParams pM pF hashKeyLen eps) hImpl k) g q =
      (uniformWord pF.inLen).bind fun r =>
        (g r).map fun y => r ++ CarterWegman.addTag pF.outLen (StreamCipher.dec1 w) y := by
  unfold CarterWegman.signWith
  rw [hk_eq, hw]
  simp

/-- **One query**: the inner layer's joint oracle from `fS k S` is the game's challenger from
`S`, the state mapped by `fS k`. -/
theorem step_map (g : List Bool → PMF (List Bool)) (hg : PRFMAC.DetFun pF.inLen pF.outLen g)
    (k : List Bool) (q : Fin 1 × List Bool) (S : List (List Bool × List Bool)) :
    OjS pM pF (histO (ORf pM pF hashKeyLen eps hImpl (PRF.evalOracle pF.inLen g))) q (fS pF k S) =
      (gameO pM pF hashKeyLen eps hImpl g k q S).map fun r => (r.1, fS pF k r.2) := by
  unfold OjS ojS gameO PRFMAC.gameOracle
  by_cases hq : MAC.IsMsg pM q.2
  · rw [if_pos hq, okM_iff, decide_eq_true hq]
    simp only [if_true]
    obtain ⟨w, hw⟩ := hdet hImpl (encodeTuple [pwH pM pF hashKeyLen eps, k, q.2])
    rw [signWith_eval pM pF hashKeyLen eps hImpl g hg k q.2 w hw, PMF.map_bind, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hrl : r.length = pF.inLen := BitString.length_of_mem_support_uniformList hr
    obtain ⟨y, hyl, hgy⟩ := hg r hrl
    simp only [fS, histO, ORf]
    rw [ojE_eval pM pF hashKeyLen eps hImpl g k r q.2 y hrl (length_msg_le pM hq) hgy hyl, hw, hgy]
    simp only [PMF.pure_map]
    congr 1
    have hal : (CarterWegman.addTag pF.outLen (StreamCipher.dec1 w) y).length = pF.outLen :=
      CarterWegman.length_addTag _ _ _
    simp [histOf, List.take_of_length_le (le_of_eq hal), List.take_left' hrl]
  · rw [if_neg hq, okM_iff, decide_eq_false hq]
    simp only [Bool.false_eq_true, if_false, PMF.bind_const, PMF.pure_map]

theorem inv_step (g : List Bool → PMF (List Bool)) (hg : PRFMAC.DetFun pF.inLen pF.outLen g)
    (k : List Bool) (q : Fin 1 × List Bool) (S : List (List Bool × List Bool))
    (hS : InvSg pM pF hashKeyLen eps hImpl g k S) :
    ∀ y ∈ (gameO pM pF hashKeyLen eps hImpl g k q S).support,
      InvSg pM pF hashKeyLen eps hImpl g k y.2 := by
  intro y hy
  unfold gameO PRFMAC.gameOracle at hy
  split_ifs at hy with hq
  · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨w, hw⟩ := hdet hImpl (encodeTuple [pwH pM pF hashKeyLen eps, k, q.2])
    rw [signWith_eval pM pF hashKeyLen eps hImpl g hg k q.2 w hw] at ht
    obtain ⟨r, hr, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    have hrl : r.length = pF.inLen := BitString.length_of_mem_support_uniformList hr
    obtain ⟨y, hyl, hgy⟩ := hg r hrl
    rw [hgy, PMF.pure_map, PMF.mem_support_pure_iff] at ht
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hS e he
    · rw [List.mem_singleton] at he
      subst he
      exact ⟨hq, r, y, w, hrl, hyl, hgy, hw, ht⟩
  · rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hS

/-! ### The reduction law -/

theorem oj_castSucc (O' : Fin 1 × List Bool → StateT Unit PMF (List Bool)) :
    (fun q : Fin 1 × List Bool => OjE pM pF hashKeyLen eps hImpl O' (q.1.castSucc, q.2)) =
      ORf pM pF hashKeyLen eps hImpl O' := by
  funext q st
  have hq : q.1.castSucc = (0 : Fin 2) := by
    have : q.1 = 0 := Subsingleton.elim _ _
    rw [this]; rfl
  simp [OjE, ORf, hq]

/-- **The law of `B_F`**: its verdict is distributed as the outcome of the game. -/
theorem law_machB (g : List Bool → PMF (List Bool)) (hg : PRFMAC.DetFun pF.inLen pF.outLen g)
    (A : Machine 1) :
    ((machB pM pF hashKeyLen eps hImpl A).runWith (PRF.evalOracle pF.inLen g) (PRF.paramsWord pF)
        ()).map (fun x => decide (x.1 = [true])) =
      CarterWegman.gameWith pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF.inLen pF.outLen
        hImpl g A := by
  rw [runWith_machB, Fetch.runWith_fetch, oj_castSucc]
  simp only [OjE, show (1 : Fin 2) ≠ 0 by decide, if_false, oj1, PMF.bind_bind, PMF.pure_bind,
    PMF.map_comp, PMF.map_bind]
  unfold CarterWegman.gameWith
  refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [runWith_Rl, runWith_L1, PMF.bind_map]
  have h0 : ((), ((some k, ()), ([] : List (Fin 1 × List Bool)))) = fS pF k [] := rfl
  rw [h0]
  have hst := runWith_stateMap (gameO pM pF hashKeyLen eps hImpl g k)
    (OjS pM pF (histO (ORf pM pF hashKeyLen eps hImpl (PRF.evalOracle pF.inLen g)))) (fS pF k)
    (step_map pM pF hashKeyLen eps hImpl g hg k) (A.machine.runOracle A.time (w0M pM)) []
  rw [Machine.runWith, hst, PMF.bind_map, PRFMAC.forgeWith, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hinv := PRFMAC.runWith_support_inv (gameO pM pF hashKeyLen eps hImpl g k)
    (InvSg pM pF hashKeyLen eps hImpl g k) (inv_step pM pF hashKeyLen eps hImpl g hg k)
    (A.machine.runOracle A.time (w0M pM)) [] (fun e he => by cases he) r hr
  simp only [Function.comp_apply, fS]
  rw [← fin_eq_wins pM pF hashKeyLen eps hImpl g hg k r.2 hinv r.1]
  rfl

/-- **`B_F` has the reduction law of Theorem 7.9.** -/
theorem reductionLaw_machB (A : Machine 1) :
    CarterWegman.ReductionLaw pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl A
      (machB pM pF hashKeyLen eps hImpl A) := by
  intro g hg
  rw [← law_machB pM pF hashKeyLen eps hImpl g hg A, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp

end Verdict

end Foundations.CWR
