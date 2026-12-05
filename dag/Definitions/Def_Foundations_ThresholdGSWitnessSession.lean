import Definitions.Def_Foundations_ThresholdGSWitnessBatch

/-! # End-to-end external proof calls for the GS proof-game distinguisher
The witness and statement packets arrive on the machine's input tape.
Each row consumes exactly one ordinary proof-oracle answer; the exported
journal pairs every answer with its own share and preserves oracle state. -/
namespace Foundations.ThresholdGSWitnessSession
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM ThresholdGSWitnessBatch
open Cascade.PacketChain ROMStatefulDriver
abbrev Job := Word × Word
/-- The proof-game wire query pairs the secret exponent with the DLEQ statement. -/
def shareJob (secret key base share : Word) : Job :=
  (encodeTuple [secret,encodeTuple [key,base,share]],share)

theorem shareJob_width (secret key base share : Word) (n w : ℕ) (hs : secret.length=n)
    (hk : key.length=w) (hb : base.length=w) (hz : share.length=w) :
    (shareJob secret key base share).1.length=2*n+12*w+8 := by
  simp [shareJob,GGM.length_encodeTuple',hs,hk,hb,hz]
  <;> omega

def queries (js : List Job) := js.flatMap Prod.fst
def shares (js : List Job) := encodeTuple (js.map Prod.snd)
def store (js : List Job) (a : Word) := encodeTuple [queries js,shares js,a]
def push (a : Word) (j : Job) (proof : Word) := a++MultiTapeTM.frame (encodeTuple [j.2,proof])
variable {σ : Type}
abbrev Host (σ : Type) := Fin 1 × Word → StateT σ PMF Word

noncomputable def calls (O : Host σ) : List Job → Word → σ → PMF (Word × σ)
  | [],a,s => PMF.pure (a,s)
  | j::js,a,s => (O (0,j.1) s).bind (fun z => calls O js (push a j z.1) z.2)

inductive Fits (Q w B L : ℕ) (O : Host σ) : List Job → Word → σ → Prop where
  | done (a s) (fit : (encodeTuple [store [] a,[]]).length ≤ B) : Fits Q w B L O [] a s
  | next {j js a s} (hq : j.1.length=Q) (hz : j.2.length=w)
    (fit : (encodeTuple [store (j::js) a,[]]).length ≤ B)
    (answer : ∀ y∈(O (0,j.1) s).support,y.1.length ≤ L ∧
      (encodeTuple [y.1,MultiTapeTM.frame j.2,queries js,shares js,a]).length ≤ B)
    (rest : ∀ y∈(O (0,j.1) s).support,Fits Q w B L O js (push a j y.1) y.2) : Fits Q w B L O (j::js) a s

private theorem sourceLaw {τ : Type} (K nin cap : ℕ) (J : Fin 3 × Word → StateT τ PMF Word)
    (x : Word) (hx : x.length=nin) (s : τ) (fit : ∀ st r,r ∈ (J (0,[]) st).support → r.1.length ≤ cap) :
    (source K nin cap).runWith J x s = (J (2,x) s).bind (fun a =>
      (OPRFOneMorePrefetchDriver.calls (fun q => J (q.1.castSucc,q.2)) K a.2).bind
        (fun st => J (0,[]) st)) := by
  rw [source,InSubmit.runWith_submit _ _ J x hx]
  apply congrArg (PMF.bind _);funext a
  rw [OPRFOneMorePrefetchDriver.run]
  apply congrArg (PMF.bind _);funext st
  rw [QFetchU.machine_law _ _ _ _ _ (fit st)]
  conv_rhs => rw [←PMF.bind_pure (J (0,[]) st)]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [LamportR.runWith_closed,GGMHM.run_idM _ _ (fit st r hr),PMF.pure_map]

private theorem localRead {τ : Type} (F : Plan 3 1) (Q : Fin 3) (M : Machine)
    (tag : F Q=localM M) (L : ℕ) (O : Host τ) (x s a v : Word) (u : τ)
    (h : M.run (encodeTuple [s,x])=PMF.pure (encodeTuple [a,v])) :
    host F L O (Q,x) (s,u)=PMF.pure (a,v,u) := by
  simp [host,tag,localM,OPRFOneMorePairResult.effect,h,OPRFOneMorePairResult.reads]

theorem fetch (Q w B L : ℕ) (O : Host σ) (a : Word) (s : σ)
    (fit : (encodeTuple [store [] a,[]]).length ≤ B) :
    port Q w B L O (0,[]) (store [] a,s)=PMF.pure (a,store [] a,s) := by
  apply localRead _ 0 (chain (openPrivate B) journal).M rfl
  apply pure_chain _ _ _ _ (openPrivate_run _ _ _ fit)
  exact fun cap => journal_run _ _ _ _ cap

private theorem finished (Q w B L : ℕ) (O : Host σ) (js : List Job) (a : Word) (s : σ)
    (fit : Fits Q w B L O js a s) :
    let J := port Q w B L O
    ((OPRFOneMorePrefetchDriver.calls (fun q : Fin 2 × Word => J (q.1.castSucc,q.2)) js.length (store js a,s)).bind
      (fun st => J (0,[]) st)).map (fun r => (r.1,r.2.2)) = calls O js a s := by
  induction fit with
  | done a s h => simp [OPRFOneMorePrefetchDriver.calls,fetch _ _ _ _ O a s h,calls]
  | @next j js a s hq hz h answer rest ih =>
    intro J
    have tx := roundLaw Q w B L O j.1 j.2 (queries js) (shares js) a s hq hz h answer
    simp only [List.length_cons,OPRFOneMorePrefetchDriver.calls,calls,PMF.bind_bind,PMF.map_bind]
    change (J (1,[]) (store (j::js) a,s)).bind _=_
    change J (1,[]) (store (j::js) a,s)=_ at tx
    rw [tx,PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    simpa only [J, Function.comp_apply, store, push, PMF.map_bind] using ih y hy

private theorem localWidth {τ : Type} (F : Plan 3 1) (O : Host τ) (L : ℕ)
    (st : Word × τ) (r : Word × Word × τ) (tag : (F 0).channel=none)
    (hr : r∈(host F L O (0,[]) st).support) : r.1.length ≤ (headM F 0).cost := by
  simp only [host,tag,PMF.mem_support_map_iff] at hr
  obtain ⟨v,hv,rfl⟩ := hr
  exact (sizes _ _ v hv).1

theorem execution (Q w B L : ℕ) (O : Host σ) (js : List Job) (a : Word) (s : σ) (fit : Fits Q w B L O js a s)
    (hin : (encodeTuple [[],store js a]).length ≤ B) :
    (ThresholdGSWitnessBatch.machine Q w B js.length (store js a).length L).runWith O (store js a) s=calls O js a s := by
  let F := plan Q w B
  let J := host F L O
  let cap := (headM F 0).cost
  have localPort : (F 0).channel=none := rfl
  have bound (st : Word × σ) (r : Word × Word × σ) (hr : r∈(J (0,[]) st).support) : r.1.length ≤ cap :=
    localWidth F O L st r localPort hr
  have entry : J (2,store js a) ([],s)=PMF.pure ([],store js a,s) :=
    localRead F 2 (init B).M rfl L O _ _ _ _ s (init_run _ _ _ hin)
  have run := sourceLaw js.length _ cap J (store js a) rfl ([],s) bound
  rw [entry,PMF.pure_bind] at run
  rw [ThresholdGSWitnessBatch.machine, ROMStatefulDriver.run]
  change PMF.map (fun r => (r.1,r.2.2)) ((source js.length (store js a).length cap).runWith J (store js a) ([],s))=_
  rw [run]
  exact finished Q w B L O js a s fit

end Foundations.ThresholdGSWitnessSession
