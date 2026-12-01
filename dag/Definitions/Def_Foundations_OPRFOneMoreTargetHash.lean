import Definitions.Def_Foundations_OPRFOneMoreTargetTransactions

/-! # Closed local transitions of the two-channel DH reducer
Both hashes operate on the serialized bank, caches and answer journal. An
invalid outer request or group encoding returns the empty word, preserving
both the reducer state and the ordinary one-more challenge ledger. -/
namespace Foundations.OPRFOneMoreTargetHash
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM OPRFOneMoreTapeView OPRFOneMoreTargetDriver
open OPRFOneMoreClient OPRFOneMoreDriverLayout OPRFOneMoreDriverPorts
open OPRFOneMoreFirstCache OPRFOneMoreCacheTapes OPRFOneMoreOutputTape FSCacheTape
open Cascade.PacketChain Cascade.PacketRoute OPRFOneMoreNativePorts
variable {G : Type} [DecidableEq G]

private theorem localLaw {a e : ℕ} {τ α : Type} (F : ROMStatefulDriver.Plan a e) (i : Fin a)
    (M : Machine) (port : F i=ROMStatefulDriver.localM M) (L : ℕ) (q st : Word)
    (O : Fin e × Word → StateT τ PMF Word) (l : τ) (μ : PMF α) (reply state : α → Word)
    (run : M.run (encodeTuple [st,q])=μ.map (fun u => encodeTuple [reply u,state u])) :
    ROMStatefulDriver.host F L O (i,q) (st,l)=μ.map (fun u => (reply u,state u,l)) := by
  simp only [ROMStatefulDriver.host,port,ROMStatefulDriver.localM,OPRFOneMorePairResult.exact _ _ _ _ _ run,
    PMF.map_comp,Function.comp_def]

private theorem localPure {a e : ℕ} {τ : Type} (F : ROMStatefulDriver.Plan a e) (i : Fin a)
    (M : Machine) (port : F i=ROMStatefulDriver.localM M) (L : ℕ) (q st : Word)
    (O : Fin e × Word → StateT τ PMF Word) (l : τ) (r s : Word)
    (run : M.run (encodeTuple [st,q])=PMF.pure (encodeTuple [r,s])) :
    ROMStatefulDriver.host F L O (i,q) (st,l)=PMF.pure (r,s,l) := by
  simp only [ROMStatefulDriver.host,port,ROMStatefulDriver.localM,OPRFOneMoreTargetTransactions.pureRead _ _ _ _ run,
    PMF.pure_map]

theorem first (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache Word G Word) (rep : Represents C.group T s) (cover : Covered s)
    (x : Word) (g : G) (xs : List G) (hm : T.length ≤ m) (hx : x.length ≤ n) (ht : (wire T).length ≤ n)
    (l : Ledger G) (hi : (encodeTuple [store C T s (g::xs),x]).length ≤ B) :
    let r := OPRFOneMoreHashTransaction.next C s T x g xs
    ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power) (0,x) (store C T s (g::xs),l) =
      PMF.pure (C.group r.group,store C r.table r.cache r.bank,l) := by
  intro r
  apply localPure _ 0 (chain (swap B) (fun b => firstM b m n w)).M rfl
  apply pure_chain _ _ _ _ (swap_run _ _ _ hi)
  exact fun cap => OPRFOneMoreDriverPorts.firstLaw C _ m n w width T s rep cover x g xs hm hx ht cap

theorem malformed (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (q st : Word) (l : Ledger G) (bad : decode C 1 q=none)
    (hi : (encodeTuple [st,q]).length ≤ B) :
    ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power) (1,q) (st,l) = PMF.pure ([],st,l) := by
  apply localPure _ 1 (chain (swap B) (fun b => OPRFOneMoreRequestGate.stage C R b (secondM b m n w ell).M)).M rfl
  apply pure_chain _ _ _ _ (swap_run _ _ _ hi)
  intro cap
  rw [OPRFOneMoreRequestGate.law _ _ _ _ _ _ cap,OPRFOneMoreRequestGate.effect,bad]

theorem canonical (C : Codec G Word) (q x : Word) (v : G) (valid : decode C 1 q=some (.inr (.inl (x,v)))) :
    q=encodeTuple [x,C.group v] := by
  simp only [decode,show (1:Fin 3)≠0 from by decide,ite_false,ite_true] at valid
  cases e : decodeArgs 2 q with
  | none => simp [e] at valid
  | some xs =>
    obtain ⟨len,eq⟩ := EtM.decodeArgs_some e
    rcases xs with _|⟨x',_|⟨g,_|⟨a,as⟩⟩⟩ <;> simp at len
    cases h : C.parse g with
    | none => simp [e,h] at valid
    | some t =>
      simp [e,h] at valid
      obtain ⟨rfl,rfl⟩ := valid
      rw [C.canonical _ _ h]
      exact eq.symm

theorem second (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache Word G Word) (rep : Represents C.group T s) (cover : Covered s)
    (x : Word) (g v : G) (xs : List G) (hm : T.length ≤ m) (hx : x.length ≤ n) (ht : (wire T).length ≤ n)
    (hd : s.second.length ≤ m) (hl : ell ≤ n) (hk : (secondKey C.group x v).length ≤ n) (ht2 : (wire (secondTable C.group s)).length ≤ n)
    (l : Ledger G) (q : Word) (valid : decode C 1 q=some (.inr (.inl (x,v))))
    (hi : (encodeTuple [store C T s (g::xs),q]).length ≤ B) :
    let r := OPRFOneMoreHashTransaction.next C s T x g xs
    ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power) (1,q) (store C T s (g::xs),l) =
      (OPRFOneMoreClient.secondLaw (uniformWord ell) r.cache x v).map (fun z => (z.1,store C r.table z.2 r.bank,l)) := by
  intro r
  apply localLaw _ 1 (chain (swap B) (fun b => OPRFOneMoreRequestGate.stage C R b (secondM b m n w ell).M)).M rfl
  apply pure_chain _ _ _ _ (swap_run _ _ _ hi)
  intro cap
  rw [OPRFOneMoreRequestGate.law _ _ _ _ _ _ cap,OPRFOneMoreRequestGate.effect,valid]
  have ce := canonical C q x v valid
  rw [ce,PRFMAC.length_two,PRFMAC.length_two] at cap
  have arg : (encodeTuple [x,C.group v,store C T s (g::xs)]).length ≤ (swap B).bound := by
    rw [PRFMAC.length_three];omega
  exact OPRFOneMoreDriverPorts.secondLaw C _ m n w ell width T s rep cover x g v xs hm hx ht hd hl hk ht2 arg

theorem readout (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (T : ROM.Table) (s : Cache Word G Word) (xs : List G)
    (q : Word) (l : Ledger G) (hi : (encodeTuple [store C T s xs,q]).length ≤ B) :
    ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power) (3,q) (store C T s xs,l) =
      PMF.pure (output C s,store C T s xs,l) := by
  apply localPure _ 3 (chain (extract B) readJournal).M rfl
  apply pure_chain _ _ _ _ (extract_run _ _ _ hi)
  exact fun cap => journal _ _ _ _ _ cap

end Foundations.OPRFOneMoreTargetHash
