import Definitions.Def_Foundations_RSATDF_MachFSI_F

/-!
# Modular multiply-and-power machine for the accumulator of §10.9

The four input frames hold the modulus, coefficient, base and unsigned exponent.
The first three have L payload bits and the last has E. The loader pads each
residue with a carry bit. The result is one L-bit frame. Both the modulus and
the exponent are runtime inputs. This realizes the extraction arithmetic
for a nonnegative nonmembership coefficient.
-/

namespace Foundations.AccumulatorPower

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.SchnorrM Foundations.SchnorrM.SchnorrImpl
open Foundations.RSATDF.FSI

def loadArgs (L E : ℕ) : Prog 42 :=
  rd 3 L [false] ⨾ rd 4 L [false] ⨾ rd 11 L [false] ⨾ rd 5 E []

def arithmetic : Prog 42 := map uP ModArith.powModP

def capacity (L E : ℕ) := 6 * L + 2 * E + 4

noncomputable def machine (L E : ℕ) : Machine :=
  machB 0 (loadArgs L E) arithmetic (post L) (capacity L E)

theorem shape (L E : ℕ) :
    Shape 0 (loadArgs L E) arithmetic (post L) (9 * L + 3 * E + 12) (3 * L + 3) where
  lf_setup := ⟨lf_rd .., lf_rd .., lf_rd .., lf_rd ..⟩
  cf_setup := cf_seq (cf_rd ..) (cf_seq (cf_rd ..) (cf_seq (cf_rd ..) (cf_rd ..)))
  wf_setup := ⟨wf_rd .., wf_rd .., wf_rd .., wf_rd ..⟩
  ng_core := rfl
  wf_core := wf_of_wfB (by decide)
  tbC_core := by change 1570 ≤ 8000; decide
  tbD_core := by change 4 ≤ 4; decide
  lf_post := lf_post L
  cf_post := cf_post L
  wf_post := wf_post L
  pc_pre := by simp [loadArgs, pcount, pcount_rd]; omega
  pc_post := (pcount_post L).le

theorem cost (L E : ℕ) :
    (machine L E).time + (machine L E).descLen ≤ costF * (L + E + 1)^4 := by
  apply cost_assembly _ rfl
  apply mach_cost_le (shape L E)
  · simp [arithmetic, size_map, (ModArith.bounds_powModP 0).2.2]
  · unfold capacity; omega
  · unfold capacity; omega

theorem readArg {o : Fin 42} (ho : o ≠ 0) (s : Store 42) (v : List Bool)
    (r : List (List Bool)) (pad : List Bool) (h : s 0 = encodeTuple (v :: r))
    (hb : s o = []) (L : ℕ) (hL : v.length = L) :
    run (rd o L pad) s = Function.update (Function.update s 0 (encodeTuple r)) o (v ++ pad) := by
  simpa [hb] using run_rd ho s v (encodeTuple r) pad (h.trans (frame_append v r)) L hL

def input (L E n b a k : ℕ) : List Bool :=
  encodeTuple [toBits L n, toBits L b, toBits L a, toBits E k]

theorem run_machine (L E n b a k : ℕ) (hn : n < 2^L) (hb : b < n) (ha : a < n)
    (hk : k < 2^E) :
    (machine L E).run (input L E n b a k) = PMF.pure (encodeTuple [toBits L (b*a^k%n)]) := by
  rw [machine, run_machB (shape L E), BitString.uniformList_zero, PMF.pure_map,
    List.take_of_length_le (by simp [input, capacity, encodeTuple_cons, encodeTuple_nil]; omega)]
  congr 1
  let s0 := Function.update (inputStore (0 : Fin 42) (input L E n b a k)) 2 []
  let s := run (loadArgs L E) s0
  let loaded1 := Function.update (Function.update s0 0 (encodeTuple [toBits L b, toBits L a, toBits E k]))
      (3 : Fin 42) (toBits L n ++ [false])
  let loaded2 := Function.update (Function.update loaded1 0 (encodeTuple [toBits L a, toBits E k]))
      (4 : Fin 42) (toBits L b ++ [false])
  let loaded3 := Function.update (Function.update loaded2 0 (encodeTuple [toBits E k]))
      (11 : Fin 42) (toBits L a ++ [false])
  let loaded4 := Function.update (Function.update loaded3 0 (encodeTuple []))
      (5 : Fin 42) (toBits E k ++ [])
  have hs : s = loaded4 := by
    dsimp only [s, loadArgs, run_seq]
    rw [readArg (by decide : (3 : Fin 42) ≠ 0) _ (toBits L n) [toBits L b,toBits L a,toBits E k] [false]
      (by simp [s0, inputStore, input]) (by simp [s0, inputStore]) _ (length_toBits ..)]
    rw [readArg (by decide : (4 : Fin 42) ≠ 0) _ (toBits L b) [toBits L a,toBits E k] [false]
      (by simp) (by simp [s0, inputStore]) _ (length_toBits ..)]
    rw [readArg (by decide : (11 : Fin 42) ≠ 0) _ (toBits L a) [toBits E k] [false]
      (by simp) (by simp [s0, inputStore]) _ (length_toBits ..)]
    rw [readArg (by decide : (5 : Fin 42) ≠ 0) _ (toBits E k) [] []
      (by simp) (by simp [s0, inputStore]) _ (length_toBits ..)]
  have hB : Blank19 s := by
    rw [hs]
    iterate 8 apply Blank19.update _ (by decide) _
    exact blank_init _
  have s3 : s 3 = toBits L n ++ [false] := by rw [hs]; simp [loaded4, loaded3, loaded2, loaded1]
  have s4 : s 4 = toBits L b ++ [false] := by rw [hs]; simp [loaded4, loaded3, loaded2, loaded1]
  have s11 : s 11 = toBits L a ++ [false] := by rw [hs]; simp [loaded4, loaded3, loaded2, loaded1]
  have s5 : s 5 = toBits E k := by rw [hs]; simp [loaded4, loaded3, loaded2, loaded1]
  have s1 : s 1 = [] := by rw [hs]; simp [loaded4, loaded3, loaded2, loaded1, s0, inputStore]
  have v3 := val_pad1 hn
  have v4 := val_pad1 (lt_trans hb hn)
  have v11 := val_pad1 (lt_trans ha hn)
  have hc : run arithmetic s = Function.update s 10
      (ModArith.powModW (s 3) (s 4) (s 11) (s 5)) := by
    apply ModArith.run_map_powModP uP_inj s (fun i hi => hB _ (uP_sc i hi))
    · change (s 11).length = (s 3).length; simp [s3,s11]
    · change (s 4).length = (s 3).length; simp [s3,s4]
    · change s 3 ≠ []; simp [s3]
    · change val (s 11) < val (s 3); simpa [s3,s11,v3,v11] using ha
    · change val (s 4) < val (s 3); simpa [s3,s4,v3,v4] using hb
    · change 2 * val (s 3) ≤ 2 ^ (s 3).length
      simp [s3, v3, pow_succ]; omega
  change run (post L) (run arithmetic s) 1 = _
  rw [hc]
  apply run_post_out L (L+1) _ (by omega) _ (by simp [s1])
  simp [ModArith.powModW,s3,s4,s5,s11,v3,v4,v11,ModArith.toBits_lt_val hk]

end Foundations.AccumulatorPower
