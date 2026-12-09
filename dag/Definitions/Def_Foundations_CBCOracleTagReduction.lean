import Definitions.Def_Foundations_CBCOracleTagLaw
import Definitions.Def_Foundations_CBC_RedFinal

/-! # Native zero-IV CBC inner PRF adversary on fixed-block-count messages -/
namespace Foundations.CBCOracleTagReduction
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine
open ElGamalM EtMM EtMR CTRR
open CBCOracleTagTape (W)
open CBCOracleTagPhases (clock phases prog)
open CBCOracleTagLaw (answer)

noncomputable def handlers (n L : ℕ) : Fin 1 → Relay.FwdRoutine (42 + mTapes Mc0 + 3) 1 :=
  fun _ => fwdF (CBCOracleTagPhases.machine n L) (clock n L)
noncomputable def reduction (n L : ℕ) (x : W) (A : Machine 1) :=
  InlineFwd.fwdMachine (handlers n L) (A.fixInput x) [true] (clock n L) n
noncomputable def factor (n L : ℕ) (x : W) :=
  InlineFwd.fwdFactor0 (handlers n L) (clock n L) n 1 * InlineFwd.wsFactor 1 * fixFactor x.length

theorem cost (n L : ℕ) (x : W) (A : Machine 1) :
    (reduction n L x A).cost ≤ factor n L x*A.cost := by
  have h := InlineFwd.cost_fwdMachine_le (handlers n L) (A.fixInput x) [true] (clock n L) n
  unfold reduction factor
  calc _ ≤ _ := h
       _ ≤ (InlineFwd.fwdFactor0 (handlers n L) (clock n L) n [true].length * InlineFwd.wsFactor [true].length) *
         (fixFactor x.length * A.cost) := Nat.mul_le_mul_left _ (A.cost_fixInput_le x)
       _ = _ := by simp only [List.length_singleton];ring

noncomputable def outer (n L : ℕ) (hn : 0<n) (f : W → W) :=
  PRF.evalOracle (n*L) (fun q => PMF.pure (answer n L hn f q))
noncomputable def joint (n L : ℕ) (hn : 0<n) (f : W → W) : Fin 1 × W → StateT (Unit × Unit) PMF W :=
  fun q s => ((outer n L hn f) q s.2).map (fun z => (z.1,(),z.2))

theorem obs (n L : ℕ) (hn : 0<n) (f : W → W) (q : Fin 1 × W) (u : Unit) :
    outer n L hn f q u=PMF.pure (answer n L hn f q.2,u) := by
  by_cases h : q.2.length=n*L <;> simp [outer,PRF.evalOracle,answer,h]

theorem law (n L : ℕ) (hn : 0<n) (f : W → W) (hf : ∀ z : W,z.length=n → (f z).length=n)
    (x y : W) (A : Machine 1) :
    (reduction n L x A).runWith (PRF.evalOracle n (fun z => PMF.pure (f z))) y () =
    A.runWith (outer n L hn f) x () := by
  let O := PRF.evalOracle n (fun z => PMF.pure (f z))
  have route (o : Fin 1) (q : W) (s : Unit) :
      Relay.FwdRuns O (handlers n L o) (Inline.layout q [] [true])
        (fun t => ((joint n L hn f) (o,q) (s,t)).map fun z => (Inline.layout q z.1 [true],z.2.2)) := by
    simp only [layout_G (Mc := Mc0)]
    have link := fwdRuns_of_sruns O _ _ (phases n L) (G Mc0 q (lv [] [true])) ⟨q,rfl⟩
    simpa only [handlers,joint,obs,PMF.pure_map,O,CBCOracleTagLaw.law n L hn f hf] using link
  have size (q : W) : (answer n L hn f q).length ≤ n := by
    unfold answer
    split
    · next h =>
      obtain ⟨_,hw,_⟩ := ANSIRawMachine.chunks n hn q ⟨L,h⟩
      exact (BlockTagStages.digest_width _ _ hf _ (by simp) _ hw).le
    · simp
  unfold reduction
  rw [InlineFwd.runWith_fwdMachine (handlers n L) (A.fixInput x) [true] (clock n L) n O
    (fun _ : Unit => [true]) (fun _ => True) (joint n L hn f) (fun _ => le_rfl)
    (fun o q s _ _ => route o q s) (by
      intro o q s t _ _ z hz
      simp only [joint,obs,PMF.pure_map,PMF.mem_support_pure_iff] at hz
      subst z; exact ⟨trivial,size q⟩) () trivial rfl,Machine.runWith_fixInput]
  have st := Relay.runWith_stateMap (outer n L hn f) (joint n L hn f) (fun u => ((),u))
    (fun q u => rfl) (A.machine.runOracle A.time x) ()
  unfold Machine.runWith
  rw [st,PMF.map_comp]
  exact PMF.map_id _

end Foundations.CBCOracleTagReduction
