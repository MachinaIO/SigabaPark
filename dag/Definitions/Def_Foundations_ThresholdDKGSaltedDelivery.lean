import Definitions.Def_Foundations_ThresholdVESSSharedTable

/-! The proof and encryption hybrids for the distributed DKG release.
Honest provers retain the per-dealer witnesses and share the public oracle;
simulated provers receive only the public boards and keys. -/
namespace Foundations.ThresholdDKGSaltedDelivery
open SigabaNeo Cslib Cslib.Probability Cslib.Probability.PMF ROM
open ThresholdVESSDistributed ThresholdDKGDistributedGame ThresholdDKGTranscript
open ThresholdFeldmanSharing ThresholdElGamalFull
open ThresholdDKGPublicSim (Vec)
open scoped ENNReal
variable {q P N k d h J : ℕ} [Fact q.Prime] [NeZero P] {S : Type}
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)] [DecidableEq (Additive H)]
abbrev Publication := ThresholdDKGTranscript.Board N k h (Multiplicative (Additive H)) (Ct d (Additive H))
variable (g : (Additive H)) (keys : S → Fin N → (Additive H)) (x : Fin N → ZMod q) (enum : Fin J ≃ Dealers h × Fin N)
variable (mal : S → Vec q k)
abbrev Environment (q N k d h : ℕ) (S A : Type) := S → (Fin k → Multiplicative A) → (Fin N → ZMod q) →
  ThresholdDKGTranscript.Board N k h (Multiplicative A) (Ct d A) → List Word × ROM.State → PMF Bool
variable (env : Environment q N k d h S (Additive H))
abbrev DealerRecord := ThresholdVESSDistributed.Rec q k h J d S (Additive H)

theorem planned (setup : PMF S) (z : DealerRecord (q:=q) (k:=k) (h:=h) (J:=J) (d:=d) (S:=S) H)
    (hz : z∈(ThresholdDKGTranscript.records x enum (draw (d:=d) g keys) setup).support) (i : Dealers h) :
    ThresholdVESSDistributed.read (published (Multiplicative.ofAdd g) enum z i)=
      ThresholdVESSBitPlan.plan g (keys z.1.1.1) x (coeff z.1 i) (coins enum z i) := by
  obtain ⟨y,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨cs,hcs,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  have part (j : Fin N) : (cs (enum.symm (i,j))).1=ciphertext g (keys y.1.1 j) (share (coeff y i) (x j)) (cs (enum.symm (i,j))).2 := by
    have hh := (mem_support_pi_iff _ _).mp hcs (enum.symm (i,j))
    obtain ⟨r,_,eq⟩ := (PMF.mem_support_map_iff ..).mp hh
    rw [←eq]
    simp [plain]
  unfold ThresholdVESSDistributed.read ThresholdVESSBitPlan.plan
  congr 1
  · funext j
    exact part j
  · funext j
    change (coeff y i j).val • g=(coeff y i j) • g
    rw [←Nat.cast_smul_eq_nsmul (R:=ZMod q),ZMod.natCast_zmod_val]

noncomputable def release (w b t n : ℕ) (hash : ROM.Params) (s : ROM.State) (ids : List (Dealers h)) :
    Test S (Multiplicative (Additive H)) (Ct d (Additive H)) k N h q := fun z C shares board =>
  (ThresholdVESSSharedTable.run (fun i => ThresholdVESSSaltedROM.simulator H g (keys z) x
    (ThresholdVESSDistributed.read (board i)) w b t n hash) ids s).bind (env z C shares board)

noncomputable def actual (w b n : ℕ) (hash : ROM.Params) (s : ROM.State) (ids : List (Dealers h)) (setup : PMF S) : PMF Bool :=
  (ThresholdDKGTranscript.records x enum (draw (d:=d) g keys) setup).bind fun z =>
    let total := z.1.2+prev mal z.1.1
    (ThresholdVESSSharedTable.run (fun i => ThresholdVESSSaltedROM.prover H g (keys z.1.1.1) x
      (coeff z.1 i) (coins enum z i) w b n hash) ids s).bind
      (env z.1.1.1 (commit (Multiplicative.ofAdd g) total) (fun i => share total (x i)) (published (Multiplicative.ofAdd g) enum z))

theorem erase (setup : PMF S) (L : Finset (Fin N)) (T : Test S (Multiplicative (Additive H)) (Ct d (Additive H)) k N h q) :
    ((ThresholdDKGTranscript.records x enum (draw (d:=d) g keys) setup).bind fun z =>
      let total := z.1.2+prev mal z.1.1
      T z.1.1.1 (commit (Multiplicative.ofAdd g) total) (fun i => share total (x i)) (published (Multiplicative.ofAdd g) enum z)) =
    ThresholdDKGDistributedGame.real (Multiplicative.ofAdd g) x L enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys)) mal setup T := by
  unfold ThresholdDKGDistributedGame.real ThresholdDKGEncryptionHybrid.game records
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind (seed setup));funext y
  rw [PMF.bind_map]
  have ct (i : Fin J) : ThresholdDKGEncryptionHybrid.slot (encryptAt enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys))) (replaceAt L enum) (plain x enum) 0 0 y i =
      (draw (d:=d) g keys y.1.1 (enum i).2 (plain x enum y i)).map Prod.fst := by
    simp [ThresholdDKGEncryptionHybrid.slot,encryptAt,enc]
  rw [funext ct,pi_map,PMF.bind_map]
  rfl

theorem substitution (setup : PMF S) (L : Finset (Fin N)) (w b t n : ℕ) (hw : 2*P≤2^w)
    (hp : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (hash : ROM.Params) (s : ROM.State) (ids : List (Dealers h)) :
    CloseTo (actual H g keys x enum mal env w b n hash s ids setup)
      (ThresholdDKGDistributedGame.real (Multiplicative.ofAdd g) x L enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys)) mal setup
        (release H g keys x env w b t n hash s ids))
      (ids.length*((s.table.length+ids.length:ℕ)*((2:ℝ≥0∞)^n)⁻¹+(3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t))) := by
  rw [←erase H g keys x enum mal setup L]
  apply CloseTo.bind_right
  intro z hz
  apply CloseTo.bind_left
  apply ThresholdVESSSharedTable.compose
  · intro i state
    rw [planned H g keys x enum setup z hz i]
    exact ThresholdVESSSaltedROM.proof H g (keys z.1.1.1) x (coeff z.1 i) (coins enum z i) w b t n hw hp hb hd hash state
  · intro i state v hv
    exact ThresholdVESSSharedTable.growth _ _ _ _ _ _ hv

end Foundations.ThresholdDKGSaltedDelivery
