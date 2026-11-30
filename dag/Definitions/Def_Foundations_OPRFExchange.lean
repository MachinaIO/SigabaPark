import Definitions.Def_Foundations_OPRFDialogue

/-! Full alternating rounds from a stored receiver history. The sender starts
each session with its persistent secret, and the application receives the
receiver's local output only. -/
namespace Foundations.OPRFDialogue
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM Turing Cslib
open AdaptiveOTSessions OTSessionLoop

noncomputable def roundM (B : ℕ) (P S : Party) := (half B P).andThenLin (half B S)
noncomputable def exchange (P S : Party) (x : State) := (next P x).bind (next S)

theorem round_run (B : ℕ) (P S : Party) (hp : P.machine.time≤B) (hs : S.machine.time≤B)
    (x : State) (hx : fits B x) : (roundM B P S).run (word x)=(exchange P S x).map word := by
  rw [roundM,Machine.run_andThenLin,half_run _ _ hp x hx,PMF.bind_map,exchange,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  exact half_run _ _ hs _ (next_fits B P hp x hx y hy)

theorem exchange_fits (B : ℕ) (P S : Party) (hp : P.machine.time≤B) (hs : S.machine.time≤B)
    (x : State) (hx : fits B x) (z) (hz : z∈(exchange P S x).support) : fits B z := by
  obtain ⟨y,hy,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  exact next_fits B S hs _ (next_fits B P hp _ hx y hy) _ hz

def bootP (B : ℕ) (k : Word) : Prog 42 :=
  NumberKit.emitW 3 [false] ⨾ frmN 3 0 B ⨾ frmN 41 3 (2*B+2) ⨾ NumberKit.emitW 41 (MultiTapeTM.frame k)

noncomputable def boot (B : ℕ) (k : Word) := pM (bootP B k) B

theorem boot_flags (B : ℕ) (k : Word) : (bootP B k).LoopFree ∧ (bootP B k).CoinFree :=
  ⟨⟨DHM.lf_emitW ..,lf_frmN ..,lf_frmN ..,DHM.lf_emitW ..⟩,
   EtMR.cf_seq2 (NumberKit.coinFree_emitW ..) (EtMR.cf_seq2 (cf_frmN ..) (EtMR.cf_seq2 (cf_frmN ..) (NumberKit.coinFree_emitW ..)))⟩

theorem boot_run (B : ℕ) (k h : Word) (hh : h.length≤B) :
    (boot B k).run h=PMF.pure (word ⟨[],h,k⟩) := by
  rw [boot,run_pM _ (boot_flags ..).1 (boot_flags ..).2 _ _ hh]
  simp only [bootP,run_seq,NumberKit.run_emitW]
  rw [run_frmN (o:=3) (a:=0) (by decide) _ _ (by simpa [inputStore] using hh),
    run_frmN (o:=41) (a:=3) (by decide) _ _ (by simp [inputStore,length_frame];omega)]
  simp [word,pair,inputStore,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.frame]

noncomputable def expose (B : ℕ) :=
  parseM [1,2] (.prim (.copy 41 1)) (packetCap B+1) (packetCap B)

theorem expose_run (B : ℕ) (s : State) (hs : fits B s) :
    (expose B).run (word s)=PMF.pure (pair (s.message,s.active)) := by
  have hh := word_cap B s hs
  have h1 : (pair (s.message,s.active)).length≤4*B+2 := by
    obtain ⟨h1,h2,_⟩ := hs
    simp [pair,ElGamalR.length_encodeTuple];omega
  have h2 := hs.2.2
  rw [expose,word,run_parseM _ (by unfold Reserved;decide) (.prim (.copy 41 1) : Prog 42) (by trivial) rfl _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro a (rfl|rfl) <;> unfold packetCap <;> omega) hh]
  rfl

noncomputable def buffer (B : ℕ) (P S : Party) := packetCap B + (roundM B P S).time

noncomputable def protocol (B t : ℕ) (P S : Party) (k : Word) (finish : Machine) :=
  (boot B k).andThenLin ((repeats (roundM B P S) (buffer B P S) t).andThenLin ((expose B).andThenLin finish))

noncomputable def real (t : ℕ) (P S : Party) (k : Word) (finish : Machine) (h : Word) :=
  (sessions (exchange P S) t ⟨[],h,k⟩).bind fun x => finish.run (pair (x.message,x.active))

theorem protocol_run (B t : ℕ) (P S : Party) (k : Word) (finish : Machine)
    (hp : P.machine.time≤B) (hs : S.machine.time≤B) (hk : k.length≤B) (h : Word) (hh : h.length≤B) :
    (protocol B t P S k finish).run h = real t P S k finish h := by
  let R := roundM B P S
  have cap (x : Word) (_ : x.length≤buffer B P S) (y) (hy : y∈(R.run x).support) :
      y.length≤buffer B P S := (ElGamalR.length_le_time_of_mem_run R _ _ hy).trans (Nat.le_add_left ..)
  have init : fits B ⟨[],h,k⟩ := ⟨by simp,hh,hk⟩
  rw [protocol,Machine.run_andThenLin,boot_run _ _ _ hh,PMF.pure_bind,Machine.run_andThenLin,
    run_repeats _ _ _ cap _ ((word_cap B _ init).trans (Nat.le_add_right ..))]
  suffices ∀ j (x : State),fits B x →
      ((sessions R.run j (word x)).bind ((expose B).andThenLin finish).run) =
      (sessions (exchange P S) j x).bind fun y => finish.run (pair (y.message,y.active)) by
    exact this t _ init
  intro j
  induction j with
  | zero =>
    intro x hx
    simp only [sessions,PMF.pure_bind,Machine.run_andThenLin,expose_run B x hx]
  | succ j ih =>
    intro x hx
    simp only [sessions,PMF.bind_bind]
    rw [show R.run (word x)=_ from round_run B P S hp hs x hx,PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    exact ih y (exchange_fits B P S hp hs x hx y hy)

end Foundations.OPRFDialogue
