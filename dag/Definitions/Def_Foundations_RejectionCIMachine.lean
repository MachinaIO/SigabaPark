import Definitions.Def_Foundations_RejectionCIAdapter

/-! Boneh–Shoup Theorem 9.1 (pp. 363–365). A single-channel CI machine
composes the final-output driver, the private phase inliner, the replay-aware
two-channel CPA wrapper and the selected-plaintext interface. -/
namespace Foundations.RejectionCIMachine
open SigabaNeo Cslib RejectionGuess RejectionCIPhase RejectionCIForward
open RejectionRouter AuthenticatedRejection

noncomputable def adapt (p : Cipher.Params) (b : Bool) (L : ℕ) (C : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (fun _ => RejectionCIAdapter.routine p b C.time L) C []
    (RejectionCIAdapter.clock p b C.time L) L

theorem adapt_run {σ : Type} (p : Cipher.Params) (b : Bool) (L : ℕ) (C : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (hc : ∀ q u r, r ∈ (O q u).support → r.1.length ≤ L) (x : W) (u : σ) :
    (adapt p b L C).runWith O x u = C.runWith (RejectionCIAdapter.host p b O) x u := by
  let G := RejectionCIAdapter.host p b O
  let H : Fin 1 × W → StateT (Unit × σ) PMF W := fun q s =>
    (G q s.2).map fun r => (r.1,(),r.2)
  have h := InlineFwd.runWith_fwdMachine (fun _ => RejectionCIAdapter.routine p b C.time L) C []
    (RejectionCIAdapter.clock p b C.time L) L O (fun _ : Unit => []) (fun _ => True) H (fun _ => le_rfl)
    (by intro o q s hq _; fin_cases o
        convert RejectionCIAdapter.realizes O p b C.time L q hq (fun req => hc (0,req)) using 1
        funext z; simp [G,H,PMF.map_comp,Function.comp_def])
    (by intro o q s z _ _ r hr
        rw [show H (o,q) (s,z) = (G (o,q) z).map (fun v => (v.1,(),v.2)) from rfl,
          PMF.mem_support_map_iff] at hr
        obtain ⟨v,hv,rfl⟩ := hr
        exact ⟨trivial,hc _ _ v hv⟩) () trivial rfl x u
  have e := Relay.runWith_stateMap G H (fun z => ((),z)) (fun _ _ => rfl) (C.machine.runOracle C.time x) u
  unfold adapt
  rw [h]
  unfold Machine.runWith
  rw [e,PMF.map_comp]
  exact PMF.map_id _

noncomputable def machine (p : Cipher.Params) (one b : Bool) (Te : ℕ) (A : Machine 2) (j : ℕ) : Machine 1 :=
  adapt p b (Te+1) (RejectionCPA.machine p one Te
    (RejectionCIWrapper.machine (RejectionCIDriver.machine A (Te+1)) A.time (Te+1) j))

theorem route_eq {σ : Type} (p : Cipher.Params) (one b : Bool) (O : Fin 1 × W → StateT σ PMF W) :
    route one (cpaRequest p) (RejectionCIAdapter.host p b O) = route one (CPACipher.lorPair p b) O := by
  funext q s
  obtain ⟨cs,z⟩ := s
  simp only [route,cpaRequest,RejectionCIAdapter.host]
  split <;> try rfl
  split <;> try rfl
  have h := (RejectionCIAdapter.lor_iff p false q.2).trans (RejectionCIAdapter.lor_iff p b q.2).symm
  cases a : CPACipher.lorPair p false q.2 <;> cases e : CPACipher.lorPair p b q.2 <;> simp_all

theorem route_length {σ : Type} (p : Cipher.Params) (one b : Bool) (O : Fin 1 × W → StateT σ PMF W)
    (L : ℕ) (hL : 1 ≤ L) (hc : ∀ q u r, r ∈ (O q u).support → r.1.length ≤ L)
    (q : Q) (s : History × σ) (r : W × History × σ)
    (hr : r ∈ (route one (CPACipher.lorPair p b) O q s).support) : r.1.length ≤ L := by
  obtain ⟨cs,z⟩ := s
  simp only [route] at hr
  split at hr
  · split at hr
    · rw [PMF.mem_support_pure_iff] at hr; subst r; simp
    · split at hr
      · rw [PMF.mem_support_map_iff] at hr
        obtain ⟨a,ha,rfl⟩ := hr
        exact hc _ _ _ ha
      · rw [PMF.mem_support_pure_iff] at hr; subst r; simp
  · rw [PMF.mem_support_pure_iff] at hr; subst r
    unfold rejectWord; split <;> simp_all

def arrange {σ : Type} (s : Phase × History × σ) : RejectionFrozen.Private × σ :=
  ((s.2.1,s.1),s.2.2)

theorem intertwine {σ : Type} (T : ℕ) (p : Cipher.Params) (one b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (op : Fin 4 × W) (s : Phase × History × σ) :
    RejectionCIDriver.host T p one b O op (arrange s) =
      (RejectionCIWrapper.joint T (route one (CPACipher.lorPair p b) O) op s).map
        (fun r => (r.1,arrange r.2)) := by
  rcases op with ⟨o,q⟩
  rcases s with ⟨phase,cs,z⟩
  refine Fin.lastCases ?_ (fun a => ?_) o
  · simp only [RejectionCIDriver.host,Fin.lastCases_last]
    cases phase <;> simp [RejectionCIWrapper.joint,Fin.last,
      arrange,output,RejectionFrozen.result]
  · refine Fin.lastCases ?_ (fun i => ?_) a
    · simp only [RejectionCIDriver.host,Fin.lastCases_castSucc,Fin.lastCases_last]
      simp [RejectionCIWrapper.joint,Fin.last,arrange]
    · simp only [RejectionCIDriver.host,Fin.lastCases_castSucc,RejectionCIWrapper.joint,
        Fin.val_castSucc,dif_pos i.isLt]
      fin_cases i
      · rcases phase with j | c
        · simp only [RejectionFrozen.relay,arrange,route,updated,pending,Fin.zero_eta,
            ne_eq,not_true_eq_false,decide_false,ite_false,ite_true,PMF.map_comp]
          by_cases h : one = true ∧ cs ≠ []
          · simp [h,arrange]
          · cases hh : CPACipher.lorPair p b q <;> simp [h,hh,PMF.map_comp,Function.comp_def,arrange]
        · simp [RejectionFrozen.relay,arrange,route,updated,pending,RejectionCIAdapter.none_empty]
      · rcases phase with j | c
        · cases j <;> simp [RejectionFrozen.relay,arrange,route,updated,pending,advance]
        · simp [RejectionFrozen.relay,arrange,route,updated,pending,advance]

theorem run (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (A : Machine 2)
    (j : ℕ) (k : W) :
    let Te := (impl.machine AE.Alg.enc).time
    let O := AE.ciOracle p impl k
    let x := Cipher.paramsWord p
    (machine p one b Te A j).runWith O x [] =
      ((RejectionCIDriver.machine A (Te+1)).runWith (RejectionCIDriver.host A.time p one b O)
        x (([],.inl j),[])).map (fun r => (r.1,r.2.2)) := by
  dsimp only
  let Te := (impl.machine AE.Alg.enc).time
  let O := AE.ciOracle p impl k
  let H := RejectionCIAdapter.host p b O
  let D := RejectionCIDriver.machine A (Te+1)
  let R := route one (CPACipher.lorPair p b) O
  let x := Cipher.paramsWord p
  have hc := RejectionCIScore.host_length p impl k
  have hl : ∀ w u r, r ∈ (H (0,w) u).support → r.1.length ≤ Te+1 := fun w u r hr => hc _ _ _ hr
  have he : ∀ u, H (0,[]) u = PMF.pure ([],u) := by
    intro u; simp [H,RejectionCIAdapter.host,RejectionCIAdapter.none_empty,O,AE.ciOracle,RejectionCIAdapter.invalid_length]
  rw [machine,adapt_run _ _ _ _ _ hc,RejectionCPA.run p one Te _ H hl he,route_eq]
  rw [RejectionCIWrapper.run D A.time (Te+1) j R (route_length p one b O _ (by omega) hc)]
  have h := Relay.runWith_stateMap (RejectionCIWrapper.joint A.time R)
    (RejectionCIDriver.host A.time p one b O) arrange (intertwine A.time p one b O)
    (D.machine.runOracle D.time x) (.inl j,[],[])
  change D.runWith _ x (arrange (.inl j,[],[])) = (D.runWith _ x _).map _ at h
  change _ = (D.runWith _ x (arrange (.inl j,[],[]))).map (fun r => (r.1,r.2.2))
  rw [h,PMF.map_comp,PMF.map_comp]
  rfl

theorem success (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (A : Machine 2) (j : ℕ) :
    ciProbability p impl one b A j ≤
      prob (AE.ciExp p impl (machine p one b (impl.machine AE.Alg.enc).time A j)) (fun w => w = true) :=
  RejectionCIScore.success p impl one b A j _ (run p impl one b A j)

end Foundations.RejectionCIMachine
