import Definitions.Def_Foundations_ThresholdOracleBatch
import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Transfer

/-! # Adaptive threshold decryption over a stateful base CCA port

Every accepted challenge logs the embedded ciphertext and its AD. All the
other encryption and decryption components are local. Public malformed-vector
rejection produces one rejection per server, as in the threshold game.
-/
namespace Foundations.GenericThresholdDecC.Adaptive
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Word)
open GenericThresholdDec (words sp)
abbrev Host (τ : Type) := Fin 2 × Word → StateT τ PMF Word
inductive Phase | fresh | active (corrupt : Finset ℕ) | aborted deriving DecidableEq
abbrev Private := Phase × Hybrid.ChallengeLog

def part (p : ThresholdDec.Params) (b : ℕ) (c : Word) (i : Fin p.n) :=
  (GenericThresholdSig.ShareTape.parts b p.n c).getD i []

noncomputable def locals (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (j : Fin p.n) (k : ℕ) (L : Finset ℕ) (pk d w : Word) (i : Fin p.n) :=
  PKE.enc b E (share p.n pk (i+1)) (encodeTuple [d,Hybrid.component k j L (i+1) (share p.n w (i+1))])

noncomputable def encrypt {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word)
    (host : Host τ) (log : Hybrid.ChallengeLog) (s : τ) :=
  (SecretSharing.share (Z:=words) (sp p) S m).bind fun w =>
    let request := encodeTuple [encodeTuple [d,share p.n w (j+1)],encodeTuple [d,Hybrid.fill k]]
    (ThresholdOracleBatch.exchange (List.finRange p.n) j (host (PKE.encOp,request) s)
      (locals p b E j k L pk d w)).map (fun r =>
        (encodeTuple r.1,log++[(r.1.getD j [],d)],r.2))

noncomputable def targetDec {τ : Type} (host : Host τ) (log : Hybrid.ChallengeLog) (c d : Word) (s : τ) :=
  if c ∈ log.map Prod.fst then PMF.pure (([] : Word),s) else
    (host (PKE.decOp,c) s).map fun a => (GenericThresholdDec.untag d a.1,a.2)

noncomputable def decrypt {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (j : Fin p.n) (secrets : Fin p.n → Word) (c d : Word) (host : Host τ) (log : Hybrid.ChallengeLog) (s : τ) :=
  let cap := PKE.cost (base b E)
  if VectorGuard.check p.n cap c then
    (ThresholdOracleBatch.exchange (List.finRange p.n) j (targetDec host log (part p cap c j) d s)
      (fun i => (PKE.dec b E (secrets i) (part p cap c i)).map (untag b d))).map (fun r => (encodeTuple r.1,r.2))
  else PMF.pure (encodeTuple (List.replicate p.n ([] : Word)),s)

open Classical in
noncomputable def route {τ : Type} (p : ThresholdDec.Params) (j : Fin p.n) (pk encodedSecrets : Word)
    (outerBit : Bool)
    (enc : Finset ℕ → Word → Word → Hybrid.ChallengeLog → τ → PMF (Word × Hybrid.ChallengeLog × τ))
    (dec : Word → Word → Hybrid.ChallengeLog → τ → PMF (Word × τ)) :
    Fin 3 × Word → StateT (Private × τ) PMF Word := fun q s =>
  let keep := PMF.pure (([] : Word),s)
  if q.1=ThresholdDec.setupOp then
    match s.1.1,decodeSet q.2 with
    | .fresh,some L =>
      if IsIndexSet p.n (p.t-1) L then
        if j.val+1 ∈ L then PMF.pure ([],(.aborted,s.1.2),s.2)
        else PMF.pure (encodeTuple [pk,pk,encodeTuple (sharesAt p.n encodedSecrets L)],(.active L,s.1.2),s.2)
      else keep
    | _,_ => keep
  else match s.1.1 with
    | .active L =>
      if q.1=ThresholdDec.encOp then
        match decodeArgs 3 q.2 with
        | some [a,b',d] =>
          if ThresholdDec.IsMsg p a ∧ ThresholdDec.IsMsg p b' ∧ a.length=b'.length ∧ ThresholdDec.IsAD p d then
            (enc L (if outerBit then b' else a) d s.1.2 s.2).map
              (fun r => (r.1,(.active L,r.2.1),r.2.2))
          else keep
        | _ => keep
      else match decodeArgs 2 q.2 with
        | some [c,d] =>
          if ThresholdDec.IsAD p d ∧ d ∉ s.1.2.map Prod.snd then
            (dec c d s.1.2 s.2).map (fun r => (r.1,s.1,r.2))
          else keep
        | _ => keep
    | _ => keep

noncomputable def handler {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (pk encodedSecrets : Word) (secrets : Fin p.n → Word)
    (outerBit : Bool) (host : Host τ) :=
  route p j pk encodedSecrets outerBit
    (fun L m d => encrypt p b S E k j L pk m d host)
    (fun c d => decrypt p b E j secrets c d host)

/-- The base CCA state is unchanged by every simulated decryption, including component replays. -/
theorem target_law (b : PKE.Params) (E : Impl PKE.sig) (hc : PKE.Correct b E) (pk sk c d : Word)
    (hk : (pk,sk) ∈ (PKE.keyGen b E).support) (bit : Bool) (log : Hybrid.ChallengeLog)
    (hw : Hybrid.Witnessed b E pk log) (fresh : d ∉ log.map Prod.snd) :
    targetDec (PKE.ccaOracle b E false bit pk sk) log c d (log.map Prod.fst) =
      ((PKE.dec b E sk c).map (untag b d)).map (fun a => (a,log.map Prod.fst)) := by
  rw [← Hybrid.decrypt_component b E hc pk sk hk log hw bit c d fresh]
  by_cases h : c ∈ log.map Prod.fst
  · simp [targetDec,h]
  · simp only [targetDec,if_neg h,PKE.ccaOracle,show PKE.decOp ≠ PKE.encOp by decide,ite_false,h,PMF.map_comp]
    rfl

end Foundations.GenericThresholdDecC.Adaptive
