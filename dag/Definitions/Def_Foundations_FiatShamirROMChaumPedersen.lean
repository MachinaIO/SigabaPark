import Definitions.Def_Foundations_FiatShamirROMProgramming
import Definitions.Def_Foundations_Impl_ChaumPedersen_Machines
import Definitions.Def_Foundations_ROMHashImpl

/-! # Concrete Fiat–Shamir components for non-interactive Chaum–Pedersen
Section 20.3 of Boneh–Shoup. Every proof uses the two serialized group commitments.
The dyadic tape sampler has maximum point mass at most (1+q/2^t)/q. The proof simulation
incurs this programming loss plus the statistical error of the existing Sigma simulator. -/
namespace Foundations.FiatShamirROMChaumPedersen
open SigabaNeo Cslib DLog ChaumPedersen LinearSigma ROM FiatShamirROMProgramming
open scoped ENNReal

noncomputable def atom (q t : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 + q / 2^t) * (q : ℝ≥0∞)⁻¹

theorem draw_atom {q : ℕ} [NeZero q] (t : ℕ) (a : ZMod q) : draw q t a ≤ atom q t := by
  have project : (draw q t).map ZMod.val = NumberKit.expSampler q t := by
    simp only [draw,PMF.map_comp,NumberKit.expSampler,Function.comp_def,ZMod.val_natCast]
  have fiber : ZMod.val ⁻¹' {a.val} = ({a} : Set (ZMod q)) := by
    ext b; exact (ZMod.val_injective q).eq_iff
  have eq := congrArg (fun μ : PMF ℕ => μ a.val) project
  change ((draw q t).map ZMod.val) a.val = _ at eq
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply,fiber,PMF.toOuterMeasure_apply_singleton] at eq
  rw [eq]
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  simpa [atom,NumberKit.uniformZ_apply hq,ZMod.val_lt] using NumberKit.expSampler_le hq t a.val

theorem unpredictable (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (hc : 2^p.chalLen ≤ P.q) :
    Unpredictable (R := rel P hv) p (implementation P p t) (atom P.q t) := by
  letI := Schnorr.fact_q hv
  intro x y _ u
  rw [(laws P p t hv hc).commit,PMF.map_comp]
  let f := fun r : ZMod P.q => (model P hv).vword ((model P hv).linear y r)
  have inj : Function.Injective f := by
    intro r s e
    exact congrArg Prod.fst ((model P hv).vword.injective e)
  exact RandomOracle.map_comp_apply_le_of_injective (g := id) inj
    (fun r => by simpa only [PMF.map_id] using draw_atom (q := P.q) t r) u

def capacity (P : ZpParams) := 28 * P.width + 18

theorem fits (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (hc : 2^p.chalLen ≤ P.q) (x : (rel P hv).X) (y : (rel P hv).Y) (ts)
    (hts : ts ∈ (SigmaProtocol.commit p (implementation P p t) x y).support) :
    (address y ts.1).length ≤ capacity P := by
  letI := Schnorr.fact_q hv
  rw [(laws P p t hv hc).commit] at hts
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hts
  obtain ⟨u,v,w⟩ := y
  change (encodeTuple [encodeTuple [groupWord P hv u,encodeTuple [groupWord P hv v,groupWord P hv w]],
    encodeTuple [groupWord P hv r,groupWord P hv _]]).length ≤ _
  simp [Commit.group_eq,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,Tape.Prog.length_frame,
    ElGamalM.ElG.length_elt,capacity]
  omega

/-- The existing six-state hash machine takes the framed pair as a single payload.
Its clock and description length are independent of the group table size. -/
theorem challenge_machine (P : ZpParams) (hv : P.Valid) (pw : Word) (n : ℕ)
    (y : (rel P hv).Y) (t : Word) (valid : (address y t).length ≤ capacity P)
    (s : ROM.State) (sized : ROMHashImpl.Sized ⟨capacity P,n⟩ s) :
    let B := 2*pw.length + 2*capacity P + 2
    let M := ROMHashMachine.machine B n
    M.cost = B + 2*n + 1298 ∧
      M.runWith (fun q => ROM.hash ⟨capacity P,n⟩ false q.2)
        (encodeTuple [pw,address y t]) s =
      (ROM.hash ⟨capacity P,n⟩ false (address y t) s).map fun v => (encodeTuple [v.1],v.2) := by
  intro B M
  constructor
  · rw [ROMHashMachine.uniform_cost]
  · simpa using ROMHashMachine.machine_law (fun q => ROM.hash ⟨capacity P,n⟩ false q.2)
      pw [address y t] B n (by simp [encodeTuple,Turing.MultiTapeTM.length_frame,B]; omega) s
      (fun r hr => (ROMHashImpl.reply_size ⟨capacity P,n⟩ false (address y t) s valid sized r
        (by simpa using hr)).1.le)

end Foundations.FiatShamirROMChaumPedersen
