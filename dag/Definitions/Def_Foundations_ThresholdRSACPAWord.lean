import Definitions.Def_Foundations_ThresholdRSAWordCost
import Definitions.Def_Foundations_ThresholdRSAMaskGame

/-! Exercise 22.9, concrete one-bit RSA encapsulation. The ordinary host
returns only the ciphertext and encrypted bit. The real threshold game
returns every partial response on auxiliary encryptions. The comparison
includes the corrupted dealer share, machine-sampled positive interval
masks, and the full adaptive local sampling error. -/
set_option maxHeartbeats 1000000
namespace Foundations.ThresholdRSACPAWord
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Probability Cslib.Probability.PMF
open ThresholdRSAThree (keys unmask observe)
open ThresholdRSAWordPort (attacker keyFields)
open ThresholdRSAIntervalTape (offsets)
open scoped ENNReal
abbrev Word := List Bool
variable {n : ℕ} [NeZero n]

def body (x : ZMod n) (m : Bool) := OTP.xorWord (toBits 1 x.val) [m]
noncomputable def lr (n : ℕ) [NeZero n] (rp : RSA.Params) (bit : Bool) :
    Fin 1 × Word → StateT Unit PMF Word := fun q s =>
  (uniformOfFintype (ZMod n)).map (fun x =>
    (encodeTuple [toBits (2*rp.primeBits) (x^rp.e).val,body x (if bit then hd q.2.tail else hd q.2)],s))

def cap (rp : RSA.Params) := 4*rp.primeBits+4
theorem lr_length (rp : RSA.Params) (bit : Bool) (w : Word) (s : Unit) :
    ∀ z∈(lr n rp bit (0,w) s).support,z.1.length≤cap rp := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  simp [cap,body,encodeTuple_cons,encodeTuple_nil];omega

noncomputable def realAux (rp : RSA.Params) (d : ℕ) (u v : ℤ) (m : Bool) (x : ZMod n) :=
  let c := x^rp.e
  encodeTuple [toBits (2*rp.primeBits) c.val,body x m,
    ThresholdRSAAllReplies.result (2*rp.primeBits) (fun j => ThresholdRSAThreeResidues.respond c (keys d u v j))]

noncomputable def honest (n : ℕ) [NeZero n] (rp : RSA.Params) (i : Fin 3) (d : ℕ) (k : ℤ × ℤ) (bit : Bool) :
    Fin 2 × Word → StateT Unit PMF Word := fun q s =>
  if q.1=0 then lr n rp bit (0,q.2) s else
    let uv := unmask i d k
    (uniformOfFintype (Fin 1 → ZMod n)).map fun v => (realAux rp d uv.1 uv.2 (hd q.2) (v 0),s)

theorem answer_eq (rp : RSA.Params) (d : ℕ) (i : Fin 3) (key : ∀ x : ZMod n,(x^rp.e)^d=x)
    (k : ℤ × ℤ) (b : Bool) (x : ZMod n) :
    realAux rp d (unmask i d k).1 (unmask i d k).2 b x=ThresholdRSAAuxPort.answer rp i k b x := by
  let uv := unmask i d k
  have he := ThresholdRSAThreeResidues.simulate_all d uv.1 uv.2 (x^rp.e) i
  rw [key,show keys d uv.1 uv.2 i=k from ThresholdRSAThree.keys_unmask ..] at he
  unfold realAux ThresholdRSAAuxPort.answer
  dsimp only
  rw [he]
  rfl

theorem same (rp : RSA.Params) (d : ℕ) (i : Fin 3) (key : ∀ x : ZMod n,(x^rp.e)^d=x)
    (k : ℤ × ℤ) (b : Bool) : honest n rp i d k b =
    ThresholdRSAWordPort.oracle (lr n rp b) rp i k (uniformOfFintype (Fin 1 → ZMod n)) := by
  funext q s
  by_cases h : q.1=0
  · simp only [honest,ThresholdRSAWordPort.oracle,h,ite_true]
  · simp only [honest,ThresholdRSAWordPort.oracle,h,ite_false,answer_eq rp d i key]

def accept (z : Word × Unit) := decide (z.1=[true])
noncomputable def real (A : Machine 2) (rp : RSA.Params) (n d e : ℕ) [NeZero n] (i : Fin 3) (bit : Bool) :=
  observe n d i (fun k => (((A.runWith (honest n rp i d k bit) (encodeTuple (keyFields e k)) ()).map accept) true).toReal)
noncomputable def trial (A : Machine 2) (rp : RSA.Params) (n b e : ℕ) [NeZero n] (i : Fin 3) (bit : Bool) (k : ℤ × ℤ) :=
  (((attacker A (cap rp) rp n b e i k).runWith (lr n rp bit) (encodeTuple (keyFields e k)) ()).map accept)
noncomputable def reduced (A : Machine 2) (rp : RSA.Params) (n b e maskW maskB : ℕ) [NeZero n] (i : Fin 3) (bit : Bool) :=
  ((((ThresholdRSAIntervalTape.machine n maskW maskB).run (toBits maskW 0)).bind
    (fun w => trial A rp n b e i bit (ThresholdRSAIntervalTape.decode maskW w))) true).toReal

theorem bit_loss (A : Machine 2) (rp : RSA.Params) (b e d W B : ℕ) (i : Fin 3) (bit : Bool)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : n^2<2^e) (hW : 2*n^2≤2^W)
    (key : ∀ x : ZMod n,(x^rp.e)^d=x) :
    |real A rp n d e i bit-reduced A rp n b e W B i bit|≤
      (d:ℝ)/n^2 + A.time*n/2^b + 2*(n:ℝ)^2/2^B := by
  let I := fun k => (A.runWith (honest n rp i d k bit) (encodeTuple (keyFields e k)) ()).map accept
  let U := uniformOfFintype (Fin 2 → ZMod (n^2))
  let T := trial A rp n b e i bit
  have shift := ThresholdRSAThree.single_view_bound n d (NeZero.pos n) i (fun k => ((I k) true).toReal)
    (fun k => ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) ((I k).coe_le_one true)⟩)
    (ThresholdRSAThree.shift_bound n d (NeZero.pos n))
  have eq := ThresholdRSAMaskGame.ideal (n:=n) i I
  change |real A rp n d e i bit-observe n 0 i _|≤_ at shift
  rw [← eq] at shift
  have width (v : Fin 2 → ZMod (n^2)) (j : Fin 2) : (((v j).val:ℤ)+1).natAbs<2^e := by
    change (v j).val+1<2^e
    exact Nat.lt_of_le_of_lt (v j).val_lt hk
  have adaptive : CloseTo (U.bind (fun v => I (offsets v))) (U.bind (fun v => T (offsets v)))
      (A.time*((n:ℝ≥0∞)/2^b)) := by
    apply CloseTo.bind_right
    intro v _
    have h := ThresholdRSAWordPort.adaptive A (cap rp) rp b e i (offsets v) hw hn he ⟨width v 0,width v 1⟩
      (lr n rp bit) (lr_length rp bit) (encodeTuple (keyFields e (offsets v))) ()
    rw [← same rp d i key] at h
    exact h.symm.map accept
  have aε : ENNReal.ofReal ((A.time:ℝ)*n/2^b)=A.time*((n:ℝ≥0∞)/2^b) := by
    simp [ENNReal.ofReal_div_of_pos,ENNReal.ofReal_mul,ENNReal.ofReal_pow,mul_div_assoc]
  rw [← aε] at adaptive
  have step := adaptive.abs_toReal_sub_le (by positivity) ({true} : Set Bool)
  simp only [PMF.toOuterMeasure_apply_singleton] at step
  have sim := ThresholdRSAIntervalTape.experiment hW B T
  have bε : ENNReal.ofReal (2*(n:ℝ)^2/2^B) = 2*((n^2:ℕ):ℝ≥0∞)/2^B := by
    simp [ENNReal.ofReal_div_of_pos,ENNReal.ofReal_mul,ENNReal.ofReal_pow,show 0≤(n:ℝ) by positivity]
  rw [← bε] at sim
  have last := sim.symm.abs_toReal_sub_le (by positivity) ({true} : Set Bool)
  simp only [PMF.toOuterMeasure_apply_singleton] at last
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add shift step)) last)

theorem advantage (A : Machine 2) (rp : RSA.Params) (b e d W B : ℕ) (i : Fin 3)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : n^2<2^e) (hW : 2*n^2≤2^W)
    (key : ∀ x : ZMod n,(x^rp.e)^d=x) :
    |real A rp n d e i false-real A rp n d e i true| ≤
      |reduced A rp n b e W B i false-reduced A rp n b e W B i true|+
        2*((d:ℝ)/n^2 + A.time*n/2^b + 2*(n:ℝ)^2/2^B) := by
  have l := bit_loss A rp b e d W B i false hw hn he hk hW key
  have r := bit_loss A rp b e d W B i true hw hn he hk hW key
  rw [abs_sub_comm] at r
  have mid := abs_sub_le (reduced A rp n b e W B i false) (reduced A rp n b e W B i true) (real A rp n d e i true)
  have whole := abs_sub_le (real A rp n d e i false) (reduced A rp n b e W B i false) (real A rp n d e i true)
  linarith

end Foundations.ThresholdRSACPAWord
