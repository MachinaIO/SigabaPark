import Definitions.Def_Foundations_SigmaOrClosedProver
import Definitions.Def_Foundations_SigmaOrClosedExtract

/-! The five native Sigma algorithms for the disjoint union of witnesses.
The two statements are encoded as a pair, the challenge is shared by XOR,
and the witness tag chooses the honest branch. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaOrClosedABI
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib SigmaAndABI SigmaAndClosed SigmaProtocol
open GQTape RSAHashStages RSAHashWires ShamirRoot SigmaShares

def unionEnc {X Y : Type} (l : X ↪ List Bool) (r : Y ↪ List Bool) : Sum X Y ↪ List Bool where
  toFun := Sum.elim (fun x => true::l x) (fun y => false::r y)
  inj' := by
    rintro (a|a) (b|b) h <;> simp at h ⊢ <;> exact h
abbrev relation (R S : Relation) : Relation where
  X := Sum R.X S.X
  Y := R.Y × S.Y
  encX := unionEnc R.encX S.encX
  encY := pairEnc R.encY S.encY
  rel x y := x.elim (fun l => R.rel l y.1) (fun r => S.rel r y.2)
  desc := pairWord R.desc S.desc

def eSizes (A B : Interface) (p h : ℕ) := SigmaOrClosedPublic.sizes A B p h ++ [h,SigmaOrClosedProver.frame3 h A.response B.response]
def eInputs (A B : Interface) (h : ℕ) :=
  let z := SigmaOrClosedPublic.parts 4 h A.response B.response
  let v := SigmaOrClosedPublic.parts 6 h A.response B.response
  tuple [tuple [.literal A.header,firstField 1 A.statement,firstField 2 A.commit,z.2.1,v.2.1],
    tuple [.literal B.header,secondField 1 A.statement B.statement,secondField 2 A.commit B.commit,z.2.2,v.2.2],
    .reg 3,z.1,.reg 5,v.1]
noncomputable def extractor (A B : Interface) (p h : ℕ) :=
  seq (route (eSizes A B p h) (eInputs A B h)) (SigmaOrClosedExtract.fork A B h)

theorem routeN_det (N : ℕ) (ks : List ℕ) (e : Expr) : (routeN N ks e).M.Deterministic := by
  apply XProg.deterministic_toMachineB
  generalize wires N ks e = ws
  induction ws with
  | nil => rfl
  | cons b ws ih =>
    cases b with
    | inl b => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih⟩
    | inr i => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨NumberKit.coinFree_dropN ..,rfl⟩⟩,ih⟩

theorem branch_det (n : ℕ) (a b : Stage) (ha : a.M.Deterministic) (hb : b.M.Deterministic) :
    (branch n a b).M.Deterministic := by
  let m := 4*(n+a.bound+b.bound+2)
  have s : (swap m).M.Deterministic := by
    apply Kit.deterministic_machineC
    exact SchnorrM.SchnorrImpl.cf_seq (GlueP.cf_rdL ..) (SchnorrM.SchnorrImpl.cf_seq rfl (GGMHM.cf_frmL ..))
  have k : (pick m).M.Deterministic := by
    apply Kit.deterministic_machineC
    exact SchnorrM.SchnorrImpl.cf_seq (GlueP.cf_rdL ..) (show pickP.CoinFree from rfl)
  exact seq_det _ _ (routeN_det _ _ _) (seq_det _ _ (Carry.deterministic_onFirst _ ha _)
    (seq_det _ _ s (seq_det _ _ (Carry.deterministic_onFirst _ hb _) k)))

theorem extractor_det (A B : Interface) (p h : ℕ) : (extractor A B p h).M.Deterministic := by
  have v (a : Interface) (s : Bool) : (SigmaOrClosedExtract.component s a h).M.Deterministic :=
    seq_det _ _ (route_det _ _) (seq_det _ _ (a.impl.deterministic Alg.extract rfl) (route_det _ _))
  have xor : (xorStage h).M.Deterministic := seq_det _ _ (OTP.otpMachine_deterministic 0 h) (route_det _ _)
  have cmp : (SigmaOrFork.equal h).M.Deterministic := seq_det _ _
    (GlueP.deterministic_boundedM _ (HashAuthTape.cmp_shape h).2 _) (route_det _ _)
  exact seq_det _ _ (route_det _ _) (seq_det _ _ (save_det _ _ _ xor) (seq_det _ _ (save_det _ _ _ xor)
    (seq_det _ _ (save_det _ _ _ cmp) (branch_det _ _ _ (seq_det _ _ (route_det _ _) (v B false))
      (seq_det _ _ (route_det _ _) (v A true))))))

noncomputable def implementation (A B : Interface) (pw : List Bool) (h : ℕ) : Impl sig where
  machine := ![(SigmaOrClosedProver.commit A B pw.length h).M,(SigmaOrClosedProver.respond A B pw.length h).M,
    SigmaOrClosedPublic.verifier A B pw h,(extractor A B pw.length h).M,(SigmaOrClosedProver.simulator A B pw.length h).M]
  deterministic j hj := by
    fin_cases j
    · contradiction
    · contradiction
    · exact SigmaOrClosedPublic.deterministic A B pw h
    · exact extractor_det A B pw.length h
    · contradiction

end Foundations.SigmaOrClosedABI
