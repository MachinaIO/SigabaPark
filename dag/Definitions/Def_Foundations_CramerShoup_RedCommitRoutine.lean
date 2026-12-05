import Definitions.Def_Foundations_CramerShoup_RedExchangeRoutine

/-! # Initializing the TCR reduction against the actual commitment oracle

The same key occurs in the saved game state and the external commitment record.
The initializer runs before the adversary sees its public key.
-/
namespace Foundations.CSM.CommitRoutine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM
open ExchangeRoutine
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

def target (β γ : ℕ) := encodeTuple [C.P.elt β,C.P.elt γ]

theorem limits (r : CramerShoup.Rest) (α β γ : ℕ) :
    (target C β γ).length < nn C ∧ (pending C r α β γ).length < nn C := by
  have h := width_le_Sz C
  simp [target,pending,encodeTuple_cons,encodeTuple_nil,length_secretFields,length_elt,nn,Nb,expFrameLen,W,DHM.DHImpl.W]
  omega

theorem good (hv : C.P.Valid) (t : ℕ) (x p : List Bool) (hp : p ∈ ((prepareCommit C t).run x).support) :
    Good C p := by
  rw [run_prepareCommit C hv t x] at hp
  simp only [PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hp
  obtain ⟨r,_,a,_,b,_,g,_,rfl⟩ := hp
  exact ⟨target C b g,pending C r a b g,rfl,limits C r a b g⟩

noncomputable def budget (t : ℕ) := 4*nn C+4+(prepareCommit C t).time+(finishCommit C).time

noncomputable def init (Mc : Machine) (t : ℕ) (h₁ : (prepareCommit C t).tapes ≤ Mc.tapes)
    (h₂ : (finishCommit C).tapes ≤ Mc.tapes) :=
  routine C (0 : Fin 1) Mc (prepareCommit C t) (finishCommit C) h₁ h₂ 0 C.pH.keyLen (budget C t) true

abbrev HostState := Option (List Bool × List Bool)

noncomputable def law (t : ℕ) (q : List Bool) (u : HostState) :=
  let x := q.take 1
  ((prepareCommit C t).run x).bind fun p =>
    (TCRHash.tcrOracle C.pH (0,req p) u).bind fun (s,u') =>
      ((finishCommit C).run (MultiTapeTM.frame (s.take C.pH.keyLen) ++ cont p)).map fun w => (w,u')

theorem runs (hv : C.P.Valid) (Mc : Machine) (t : ℕ) (h₁ : (prepareCommit C t).tapes ≤ Mc.tapes)
    (h₂ : (finishCommit C).tapes ≤ Mc.tapes) (q st : List Bool) (hs : st.length ≤ nn C) :
    Relay.FwdRuns (TCRHash.tcrOracle C.pH) (init C Mc t h₁ h₂) (Inline.layout q [] st)
      (fun u => (law C t q u).map fun (w,u') => (Inline.layout q [] w,u')) := by
  have hpos : 1 ≤ nn C := by unfold nn Nb Sz; omega
  have hk : C.pH.keyLen ≤ nn C := by unfold nn Nb Sz; omega
  have budgeted (a b n : ℕ) : 4*n+4 ≤ 4*n+4+a+b ∧ a ≤ 4*n+4+a+b ∧ b ≤ 4*n+4+a+b := by omega
  obtain ⟨hspace,hM,hN⟩ := budgeted (prepareCommit C t).time (finishCommit C).time (nn C)
  have h := runs_init C (TCRHash.tcrOracle C.pH) 0 Mc (prepareCommit C t) (finishCommit C)
    h₁ h₂ 0 C.pH.keyLen (budget C t) q st hpos hs hspace hM hN (good C hv t _)
  simpa only [init,law,PMF.map_bind,PMF.map_comp,Function.comp_def,
    CommitQuery.limit,Nat.min_eq_left hk] using h

private theorem replaceDraw {Y : Type} (D : PMF ℕ) (f : CramerShoup.Rest → PMF Y) :
    (CramerShoup.restLaw C D).bind (fun r => (uniformWord C.pH.keyLen).bind fun s => f {r with s := s}) =
      (CramerShoup.restLaw C D).bind f := by
  unfold CramerShoup.restLaw
  simp only [PMF.bind_bind,PMF.pure_bind]
  let S := uniformWord C.pH.keyLen
  have swap (k : ℕ → List Bool → PMF Y) : D.bind (fun a => S.bind (k a)) = S.bind (fun s => D.bind fun a => k a s) :=
    PMF.bind_comm D S k
  dsimp only [S] at swap
  simp only [swap,PMF.bind_const]

private theorem expand {R Y : Type} (R₀ : PMF R) (D : PMF ℕ) (P : PMF (List Bool))
    (word : R → ℕ → ℕ → ℕ → List Bool) (next : List Bool → PMF Y)
    (f : R → ℕ → ℕ → ℕ → PMF Y)
    (hp : P = R₀.bind fun r => D.bind fun α => D.bind fun β => D.map (word r α β))
    (hs : ∀ r ∈ R₀.support, ∀ a ∈ D.support, ∀ b ∈ D.support, ∀ g ∈ D.support, next (word r a b g) = f r a b g) :
    P.bind next = R₀.bind fun r => D.bind fun α => D.bind fun β => D.bind fun γ => f r α β γ := by
  rw [hp]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro r hr
  apply Cslib.Probability.PMF.bind_congr_on_support; intro a ha
  apply Cslib.Probability.PMF.bind_congr_on_support; intro b hb
  apply Cslib.Probability.PMF.bind_congr_on_support; intro g hg
  exact hs _ hr _ ha _ hb _ hg

noncomputable def keyed (r : CramerShoup.Rest) (a b g : ℕ) :=
  (CramerShoup.kReal C r b g).map fun k => (ddhState C r a b g k,some (target C b g,r.s))

noncomputable def respond (p : List Bool) :=
  (TCRHash.tcrOracle C.pH (0,req p) none).bind fun (s,u') =>
    ((finishCommit C).run (MultiTapeTM.frame (s.take C.pH.keyLen) ++ cont p)).map fun w => (w,u')

private theorem response (hv : C.P.Valid) (t : ℕ) (r : CramerShoup.Rest) (a b g : ℕ)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support)
    (hb : b < C.P.q) (hg : g < C.P.q) (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    respond C (commitWord C r a b g) = (uniformWord C.pH.keyLen).bind fun s => keyed C {r with s := s} a b g := by
  have hreq : req (commitWord C r a b g) = target C b g := by
    simp [req,commitWord,target,encodeTuple_cons,encodeTuple_nil,peel_frame]
  have hcont : cont (commitWord C r a b g) = pending C r a b g := by
    simp [cont,commitWord,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single]
  have hc := target_commit C b g hb hg hdom
  unfold respond
  rw [hreq,hcont,show target C b g = encodeTuple [C.P.elt b,C.P.elt g] from rfl,hc,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro s hs
  dsimp only [Function.comp_apply]
  rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hs).le,run_finishCommit C hv t a b g r s hr hs,
    PMF.map_comp]
  rfl

private theorem swapRest {Y : Type} (D : PMF ℕ) (f : ℕ → ℕ → ℕ → CramerShoup.Rest → PMF Y) :
    let R := CramerShoup.restLaw C D
    (R.bind fun r => D.bind fun a => D.bind fun b => D.bind fun g =>
      (uniformWord C.pH.keyLen).bind fun s => f a b g {r with s := s}) =
      D.bind fun a => D.bind fun b => D.bind fun g => R.bind (f a b g) := by
  intro R
  have hr (k : CramerShoup.Rest → ℕ → PMF Y) :
      R.bind (fun r => D.bind (k r)) = D.bind fun a => R.bind fun r => k r a := PMF.bind_comm R D k
  simp only [hr]
  apply congrArg; funext a; apply congrArg; funext b; apply congrArg; funext g
  exact replaceDraw C D (f a b g)

theorem law_none (hv : C.P.Valid) (t : ℕ) (q : List Bool)
    (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    let D := NumberKit.expSampler C.P.q t
    law C t q none = D.bind fun a => D.bind fun b => D.bind fun g =>
      (CramerShoup.restLaw C D).bind fun r => keyed C r a b g := by
  intro D
  let R := CramerShoup.restLaw C D
  let f := fun (r : CramerShoup.Rest) (a b g : ℕ) => (uniformWord C.pH.keyLen).bind fun s => keyed C {r with s := s} a b g
  have he := expand R D ((prepareCommit C t).run (q.take 1)) (commitWord C) (respond C) f
    (run_prepareCommit C hv t _) (fun r hr a _ b hb g hg => response C hv t r a b g hr
      (DHM.DHImpl.mem_support_expSampler hv.2.1.pos hb) (DHM.DHImpl.mem_support_expSampler hv.2.1.pos hg) hdom)
  exact he.trans (swapRest C D (fun a b g r => keyed C r a b g))

end Foundations.CSM.CommitRoutine
