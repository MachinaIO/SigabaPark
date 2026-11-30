import Definitions.Def_Foundations_PKE_HybridRecord
import Definitions.Def_Foundations_Impl_GGM_HMTable
import Definitions.Def_Foundations_ElGamal_EncKitMain
import Definitions.Def_Foundations_StreamCipher_Handler

/-!
# Running the implementation's encryption machine inside the hybrid

The implementation returns an encoded tuple. Local encryption must extract its
first output word, including the default empty word on malformed output. The
decoder below checks the framing with a loop-free tape program.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ElGamalM

def decoderP (n : ℕ) : Prog 42 := dec1P 0 41 1 2 3 4 5 n

/-- Input for this submachine is the algorithm input tuple (parameters, pk, message).
Its output is the ciphertext itself, in the same representation as a challenge reply. -/
noncomputable def localEnc (impl : Impl sig) : Machine :=
  let M := impl.machine Alg.enc
  M.andThenLin (GGMHM.pM (decoderP M.time) M.time)

theorem run_localEnc (p : Params) (impl : Impl sig) (pk m : List Bool) :
    (localEnc impl).run (encodeTuple [paramsWord p, pk, m]) = enc p impl pk m := by
  rw [localEnc, Machine.run_andThenLin, enc, Glue.out1_eq_map _ _ rfl, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  let n := (impl.machine Alg.enc).time
  have hwlen : w.length ≤ n := ElGamalR.length_le_time_of_mem_run _ _ _ hw
  have hd : Dist7 (0 : Fin 42) 41 1 2 3 4 5 := by constructor <;> decide
  change (GGMHM.pM (decoderP n) n).run w = _
  rw [GGMHM.run_pM (decoderP n) (lf_dec1P ..) (cf_dec1P ..) _ _ hwlen]
  change PMF.pure (Prog.run (dec1P 0 41 1 2 3 4 5 n) (inputStore 0 w) 41) = _
  rw [run_dec1P hd n _ (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore])
    (by simpa [inputStore] using hwlen)]
  simp [inputStore]

/-- Uniform cost in the implementation size; the public key, message, and adversary
do not enter the decoder's clock. -/
theorem localEnc_cost (impl : Impl sig) :
    (localEnc impl).cost ≤ 500000 * cost impl * (GGMHM.KM * (16 * (cost impl + 1)) ^ 2) := by
  let M := impl.machine Alg.enc
  have hm : M.cost ≤ cost impl := by unfold M Machine.cost cost; omega
  have ht : M.time ≤ cost impl := (show M.time ≤ M.cost by unfold Machine.cost; omega).trans hm
  have hD := GGMHM.cost_pM_le (decoderP M.time) (lf_dec1P ..) M.time
  rw [decoderP, pcount_dec1P] at hD
  apply (Machine.cost_andThenLin_le_mul M _).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hm)
  exact hD.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- Query preparation on the private state tape. The first and second fields
are the schedule and framed history. The third field supplies the encryption key. -/
noncomputable def prepare (p : Params) (right : Bool) (n : ℕ) : Prog 23 :=
  ElGamalE.progA right n (ElGamalE.tblL p.msgLens) (Turing.MultiTapeTM.frame (paramsWord p))

/-- Exact optional ciphertext law for the parser and the actual encryption machine.
A valid encryption of the empty word is distinguishable from a malformed request. -/
theorem prepare_enc (p : Params) (impl : Impl sig) (right : Bool) (n j : ℕ)
    (s : Private) (q : List Bool)
    (hsch : (schedule j s.2.length).length < n) (hlog : (encodeTuple s.2).length < n)
    (hpk : s.1.length < n) (hq : q.length < n) (hlen : (encFinset p.msgLens).length < n) :
    let f := Prog.run (prepare p right n) (ElGamalE.sIn (stateWord j s) q)
    (if f 5 = [] then none else some ((localEnc impl).run (f 3))) =
      encAnswer p impl right s.1 q := by
  dsimp only
  by_cases hv : ∃ l r, q = encodeTuple [l,r] ∧ l.length ∈ p.msgLens ∧ l.length = r.length
  · obtain ⟨l, r, rfl, hl, he⟩ := hv
    have hll : l.length < n := lt_of_le_of_lt (le_length_encFinset hl) hlen
    have hrr : r.length < n := he ▸ hll
    have hr : r.length ∈ p.msgLens := he ▸ hl
    have hrun := ElGamalE.run_progA_valid p.msgLens right n
      (Turing.MultiTapeTM.frame (paramsWord p)) (schedule j s.2.length) (encodeTuple s.2)
      s.1 l r hsch hlog hpk hll hrr hl he
    have hword (a b : List Bool) : encodeTuple [a,b] =
        Turing.MultiTapeTM.frame a ++ Turing.MultiTapeTM.frame b := by
      rw [Prog.encodeTuple_cons, Prog.encodeTuple_single]
    simp only [prepare, stateWord, hword l r, hrun, ElGamalE.outAv]
    simp only [encAnswer, ← hword l r, StreamCipher.Handler.decodeArgs_two,
      IsMsg, HasLen, hl, hr, he, and_self, ite_true, ↓reduceIte]
    have hi : Turing.MultiTapeTM.frame (paramsWord p) ++ Turing.MultiTapeTM.frame s.1 ++
        Turing.MultiTapeTM.frame (if right then r else l) =
        encodeTuple [paramsWord p, s.1, if right then r else l] := by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_assoc]
    simp [hi, run_localEnc]
  · have hm : encAnswer p impl right s.1 q = none := by
      unfold encAnswer
      split
      next l r hd =>
        split
        next h => exact False.elim (hv ⟨l, r, (StreamCipher.Handler.decodeArgs_eq_some hd).symm, h.1, h.2.2⟩)
        next => rfl
      next => rfl
    rw [hm]
    obtain ⟨v, _, hr⟩ := ElGamalE.run_progA_invalid p.msgLens right n
      (Turing.MultiTapeTM.frame (paramsWord p)) (schedule j s.2.length) (some (encodeTuple s.2, s.1))
      q hsch (by intro v k h; cases h; exact ⟨hlog, hpk⟩) hq (by
        rintro ⟨_, l, r, he, hl, hr⟩
        apply hv
        exact ⟨l, r, by simpa [Prog.encodeTuple_cons, Prog.encodeTuple_nil] using he, hl, hr⟩)
    unfold prepare stateWord
    simp only [ElGamalR.encSt] at hr
    rw [hr]
    simp [ElGamalE.outAi]

/-- One bound for every field parsed or emitted by a handler. The driver clock
bounds its raw request; the other summands bound the key, schedule, and log
even after appending one more ciphertext. -/
noncomputable def fieldCap (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ) :=
  (driver p impl A).time + viewCap p impl + j + 2 +
    (A.time + 1) * (2 * (cost impl + 1) + 1) + (encFinset p.msgLens).length + 1

theorem fields_fit (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ) (s : Private)
    (hs : bounded p impl A.time s) :
    (schedule j s.2.length).length < fieldCap p impl A j ∧
    (encodeTuple s.2).length < fieldCap p impl A j ∧ s.1.length < fieldCap p impl A j := by
  obtain ⟨hk, hc, he⟩ := hs
  have hlog := log_length_le s.2 (cost impl + 1) he
  have hg := Nat.mul_le_mul_right (2 * (cost impl + 1) + 1) (Nat.le_succ_of_le hc)
  simp only [Nat.succ_eq_add_one] at hg
  simp only [fieldCap, schedule, List.length_drop, List.length_append, List.length_replicate,
    List.length_singleton]
  omega

/-- At this fixed bound the validation and selection phase followed by local
encryption implements the precise optional answer from the PKE definition. -/
theorem prepare_enc_bounded (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ)
    (right : Bool) (s : Private) (hs : bounded p impl A.time s) (q : List Bool)
    (hq : q.length ≤ (driver p impl A).time) :
    let f := Prog.run (prepare p right (fieldCap p impl A j)) (ElGamalE.sIn (stateWord j s) q)
    (if f 5 = [] then none else some ((localEnc impl).run (f 3))) =
      encAnswer p impl right s.1 q := by
  obtain ⟨hs, hl, hk⟩ := fields_fit p impl A j s hs
  exact prepare_enc p impl right _ j s q hs hl hk (by unfold fieldCap; omega)
    (by unfold fieldCap; omega)

/-- The serialized record update has enough room for the new log, including
when the appended ciphertext is empty or already occurs in the history. -/
theorem record_bounded (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ)
    (s : Private) (hs : bounded p impl A.time s) (tape : Store 8)
    (h0 : tape 0 = stateWord j s) (h2 : tape 2 = []) (h3 : tape 3 = [])
    (h4 : tape 4 = []) (h5 : tape 5 = []) (hc : (tape 1).length ≤ cost impl + 1) :
    Prog.run (recordState (fieldCap p impl A j)) tape 0 =
      stateWord j (s.1, s.2 ++ [tape 1]) := by
  obtain ⟨ha, hl, hk⟩ := fields_fit p impl A j s hs
  have hnew := log_length_le (s.2 ++ [tape 1]) (cost impl + 1) (by
    intro c hmem
    obtain h | h := List.mem_append.mp hmem
    · exact hs.2.2 c h
    · simpa only [List.mem_singleton.mp h] using hc)
  have hb := Nat.mul_le_mul_right (2 * (cost impl + 1) + 1) (Nat.succ_le_succ hs.2.1)
  have h1 := Nat.mul_le_mul_right (2 * (cost impl + 1) + 1) (Nat.succ_le_succ (Nat.zero_le A.time))
  simp only [List.length_append, List.length_singleton, Nat.one_mul] at hnew h1
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.one_mul] at h1 hb
  exact recordState_run _ j s.1 s.2 tape h0 h2 h3 h4 h5 ha hl hk
    (by unfold fieldCap; omega) (by unfold fieldCap; omega)

end Foundations.PKE.HybridRelay
