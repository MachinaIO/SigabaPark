import Definitions.Def_Foundations_OTSessionHybrid

/-! The alternating-message OPRF execution. Each local machine sees its own
state and the incoming message only. Its peer's private register is carried
across the call and is reinstated when that peer next runs. -/
namespace Foundations.OPRFDialogue
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM Turing Cslib
abbrev Word := List Bool
abbrev Local := Word × Word
def pair (x : Local) := encodeTuple [x.1,x.2]
structure State where
  message : Word
  active : Word
  peer : Word

def word (s : State) := encodeTuple [pair (s.message,s.active),s.peer]
def switch (s : State) (x : Local) : State := ⟨x.1,s.peer,x.2⟩

def swapP (B : ℕ) : Prog 42 :=
  rdN 3 1 39 (B+1) ⨾ rdN 4 1 39 (B+1) ⨾ frmN 5 3 B ⨾ frmN 5 2 B ⨾
  frmN 41 5 (4*B+2) ⨾ frmN 41 4 B

theorem swap_flags (B : ℕ) : (swapP B).LoopFree ∧ (swapP B).CoinFree :=
  ⟨⟨lf_rdN ..,lf_rdN ..,lf_frmN ..,lf_frmN ..,lf_frmN ..,lf_frmN ..⟩,
    EtMR.cf_seq2 (cf_rdN ..) (EtMR.cf_seq2 (cf_rdN ..) (EtMR.cf_seq2 (cf_frmN ..)
      (EtMR.cf_seq2 (cf_frmN ..) (EtMR.cf_seq2 (cf_frmN ..) (cf_frmN ..)))))⟩

def packetCap (B : ℕ) := 10*B+6
noncomputable def swapM (B : ℕ) := parseM [1,2] (swapP B) (4*B+3) (packetCap B)

theorem swap_run (B : ℕ) (s : State) (a : Local) (hx : a.1.length≤B) (ha : a.2.length≤B)
    (hb : s.peer.length≤B) :
    (swapM B).run (encodeTuple [pair a,s.peer])=PMF.pure (word (switch s a)) := by
  have hp : (pair a).length≤4*B+2 := by simp [pair,ElGamalR.length_encodeTuple];omega
  rw [swapM,run_parseM _ (by unfold Reserved;decide) _ (swap_flags ..).1 (swap_flags ..).2 _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro x (rfl|rfl) <;> omega)
    (by simp [packetCap,ElGamalR.length_encodeTuple] at hp ⊢;omega)]
  let s0 : Store 42 := ld [1,2] [pair a,s.peer]
  have store (i : Fin 42) : s0 i = if i=1 then pair a else if i=2 then s.peer else [] := by
    fin_cases i <;> rfl
  change PMF.pure ((swapP B).run s0 41)=_
  simp only [swapP,run_seq]
  rw [run_rdN (o:=3) (x:=1) (d:=39) (by decide) (by decide) (by decide) a.1 (MultiTapeTM.frame a.2++[]) _ _
      (by rfl) (by rfl) (by omega),
    run_rdN (o:=4) (x:=1) (d:=39) (by decide) (by decide) (by decide) a.2 [] _ _ (by simp) (by simp [store]) (by omega),
    run_frmN (o:=5) (a:=3) (by decide) _ _ (by simpa [store] using hx),
    run_frmN (o:=5) (a:=2) (by decide) _ _ (by simpa [store] using hb),
    run_frmN (o:=41) (a:=5) (by decide) _ _ (by simp [store,length_frame];omega),
    run_frmN (o:=41) (a:=4) (by decide) _ _ (by simpa [store] using ha)]
  simp [store,word,switch,pair,encodeTuple_cons,encodeTuple_nil]

theorem swap_cost (B : ℕ) : (swapM B).cost ≤ KM*(160*(B+1))^2 := by
  apply (cost_parseM_le _ (swap_flags B).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [packetCap,swapP,pcount,pcount_frmN,pcount_rdN];omega

structure Party where
  machine : Machine
  step : Local → PMF Local
  computes : ∀ x,machine.run (pair x)=(step x).map pair

noncomputable def half (B : ℕ) (P : Party) := (Carry.onFirst P.machine (packetCap B)).andThenLin (swapM B)
noncomputable def next (P : Party) (s : State) := (P.step (s.message,s.active)).map (switch s)
def fits (B : ℕ) (s : State) := s.message.length≤B ∧ s.active.length≤B ∧ s.peer.length≤B

theorem word_cap (B : ℕ) (s : State) (h : fits B s) : (word s).length≤packetCap B := by
  obtain ⟨h1,h2,h3⟩ := h
  simp [word,packetCap,pair,ElGamalR.length_encodeTuple];omega

theorem local_cap (P : Party) (x y : Local) (hy : y∈(P.step x).support) :
    y.1.length ≤ P.machine.time ∧ y.2.length ≤ P.machine.time := by
  have h : pair y∈((P.step x).map pair).support := (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
  rw [←P.computes x] at h
  have h' := ElGamalR.length_le_time_of_mem_run P.machine (pair x) (pair y) h
  simp [pair,ElGamalR.length_encodeTuple] at h';omega

theorem next_fits (B : ℕ) (P : Party) (hb : P.machine.time≤B) (s : State) (hs : fits B s) (v)
    (hv : v∈(next P s).support) : fits B v := by
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  obtain ⟨h1,h2⟩ := local_cap P _ y hy
  exact ⟨h1.trans hb,hs.2.2,h2.trans hb⟩

theorem half_run (B : ℕ) (P : Party) (hb : P.machine.time≤B) (s : State) (hs : fits B s) :
    (half B P).run (word s)=(next P s).map word := by
  rw [half,Machine.run_andThenLin,word,encodeTuple_cons,Carry.run_onFirst P.machine _ _ _
    (by simpa only [word,encodeTuple_cons] using word_cap B s hs),P.computes]
  simp only [next,PMF.bind_map,PMF.map_comp,Function.comp_def,←PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  obtain ⟨h1,h2⟩ := local_cap P _ y hy
  exact swap_run B s y (h1.trans hb) (h2.trans hb) hs.2.2

end Foundations.OPRFDialogue
