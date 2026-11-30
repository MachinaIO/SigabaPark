import Definitions.Def_Foundations_PKE_HybridPhase
import SigabaNeoStd.Machines.Prog.CoinFreeX

/-! # Ciphertext production and recording on the shared register layout

Both the 23-register encryption parser and the 8-register history updater use
registers beginning at 7. The public state, raw query, machine input/output and
oracle input/output registers stay outside this block.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM EtMR Turing

def localReg {k : ℕ} (hk : k ≤ 35) (i : Fin k) : Fin 42 := ⟨i.val + 7, by omega⟩

theorem localReg_inj {k : ℕ} (hk : k ≤ 35) : Function.Injective (localReg hk) := by
  intro a b h; apply Fin.ext
  have := congrArg Fin.val h
  simp only [localReg] at this; omega

abbrev ep := localReg (show 23 ≤ 35 by decide)
abbrev rp := localReg (show 8 ≤ 35 by decide)

theorem mapped_lf {k m : ℕ} (f : Fin k → Fin m) : ∀ p : Prog k, p.LoopFree → (Prog.map f p).LoopFree
  | .prim _, _ | .coin _, _ => trivial
  | .seq p q, h | .ifBlank _ p q, h | .ifBit _ p q, h =>
    ⟨mapped_lf f p h.1, mapped_lf f q h.2⟩
  | .loop _ _, h => False.elim h

theorem mapped_count {k m : ℕ} (f : Fin k → Fin m) : ∀ p : Prog k, pcount (Prog.map f p) = pcount p
  | .prim _ | .coin _ => rfl
  | .seq p q | .ifBlank _ p q | .ifBit _ p q => by simp only [Prog.map, pcount, mapped_count f p, mapped_count f q]
  | .loop _ p => by simp only [Prog.map, pcount, mapped_count f p]

theorem mapped_read {k : ℕ} {f : Fin k → Fin 42} (hf : Function.Injective f) (p : Prog k)
    (s : Store 42) (i : Fin k) :
    (Prog.map f p).run s (f i) = p.run (s ∘ f) i := by rw [run_map hf, hf.extend_apply]

private theorem cfSeq {k : ℕ} {p q : Prog k} (h : p.CoinFree) (h' : q.CoinFree) :
    (p ⨾ q).CoinFree := by simpa only [CoinFree, coinFreeB, Bool.and_eq_true] using And.intro h h'

theorem record_cf (W : ℕ) : (recordState W).CoinFree :=
  cfSeq (cf_rdN ..) (cfSeq (cf_rdN ..) (cfSeq (cf_rdN ..) (cfSeq rfl
    (cfSeq rfl (cfSeq (cf_frmN ..) (cfSeq (cf_frmN ..) (cfSeq (cf_frmN ..) (cf_frmN ..))))))))

/-- Tape 1 holds the ciphertext, tape 2 the previous state. -/
def saveReply (W : ℕ) : Prog 42 :=
  keepP [1,2] ⨾ .prim (.copy (rp 0) 2) ⨾ .prim (.copy (rp 1) 1) ⨾
    Prog.map rp (recordState W) ⨾ .prim (.copy 2 (rp 0)) ⨾ keepP [1,2]

theorem saveReply_lf (W : ℕ) : (saveReply W).LoopFree :=
  ⟨lf_keepP _, trivial,trivial,mapped_lf _ _ (recordState_lf W),trivial,lf_keepP _⟩

theorem saveReply_cf (W : ℕ) : (saveReply W).CoinFree :=
  cf_seq2 (cf_keepP _) (cf_seq2 rfl (cf_seq2 rfl (cf_seq2 (coinFree_mapP _ (record_cf _))
    (cf_seq2 rfl (cf_keepP _)))))

theorem saveReply_count (W : ℕ) : pcount (saveReply W) ≤ 44 * W + 105 := by
  have := pcount_keepP [1,2]
  simp only [saveReply,pcount,mapped_count,recordState_count]; omega

theorem run_saveReply (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ) (s : Private)
    (hs : bounded p impl A.time s) (v : Store 42) (h2 : v 2 = stateWord j s)
    (hc : (v 1).length ≤ cost impl + 1) :
    (saveReply (fieldCap p impl A j)).run v = lv (v 1) (stateWord j (s.1, s.2 ++ [v 1])) := by
  let z := Function.update (Function.update ((keepP [1,2]).run v) (rp 0) (v 2)) (rp 1) (v 1)
  have h1 : (z ∘ rp) 1 = v 1 := by simp [z]
  have h0 : (z ∘ rp) 0 = stateWord j s := by simpa [z,rp,localReg] using h2
  have hz (i : Fin 8) (hi : 2 ≤ i.val) : (z ∘ rp) i = [] := by
    have ha : rp i ≠ rp 0 := fun h => (by have := (localReg_inj _ h); subst i; omega)
    have hb : rp i ≠ rp 1 := fun h => (by have := (localReg_inj _ h); subst i; omega)
    have hc : rp i ≠ 1 := fun h => by have := congrArg Fin.val h; simp [rp,localReg] at this
    have hd : rp i ≠ 2 := fun h => by have := congrArg Fin.val h; simp [rp,localReg] at this
    simp [z,ha,hb,run_keepP,hc,hd]
  have hrec := record_bounded p impl A j s hs (z ∘ rp) h0 (hz 2 (by decide)) (hz 3 (by decide))
    (hz 4 (by decide)) (hz 5 (by decide)) (by rw [h1]; exact hc)
  let W := fieldCap p impl A j
  let u := (Prog.map rp (recordState W)).run z
  have hu : u (rp 0) = stateWord j (s.1, s.2 ++ [v 1]) := by
    rw [show u (rp 0) = _ from mapped_read (localReg_inj _) _ z 0, hrec,h1]
  have hu1 : u 1 = v 1 := by
    unfold u
    rw [run_map (localReg_inj _), extend_apply_of_not_mem]
    · simp [z,rp,localReg,run_keepP]
    · intro i he; have := congrArg Fin.val he; simp [rp,localReg] at this
  simp only [saveReply,run_seq,run_prim,Prim.apply,run_keepP, List.mem_cons, List.not_mem_nil, or_false,
    Function.update_of_ne (by decide : (1 : Fin 42) ≠ rp 0), or_true, true_or, ite_true]
  change (keepP [1,2]).run (Function.update u 2 (u (rp 0))) = _
  funext i
  rw [run_keepP]
  by_cases ha : i = 1 <;> by_cases hb : i = 2 <;> simp [ha,hb,lv,hu,hu1]

end Foundations.PKE.HybridRelay
