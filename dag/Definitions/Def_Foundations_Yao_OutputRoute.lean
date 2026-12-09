import Definitions.Def_Foundations_Yao_WireRoute
import Definitions.Def_Foundations_Yao_GarbleCoins

/-! Select all declared outputs of a circuit from its serialized final wire
bank. The same machine routes records containing tokens or pairs of tokens. -/

namespace Foundations.Yao.OutputRoute

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM Garbling WireRoute

def one (n W : ℕ) : Prog 42 :=
  rdN 6 1 12 (W+1) ⨾ wire n W ⨾ frmN 2 7 n ⨾ .prim (.clear 6)

def addresses (os : List ℕ) := encodeTuple (os.map unary)

theorem run_one (n W i : ℕ) (ws : List (List Bool)) (rest : List Bool) (s : Store 42)
    (hi : i ≤ W) (hw : ∀ w ∈ ws, w.length = n) (hne : ws ≠ [])
    (hb : s 8 = encodeTuple ws) (ha : s 1 = frame (unary i) ++ rest)
    (h₆ : s 6 = []) (h₇ : s 7 = []) (h₉ : s 9 = []) (h₁₀ : s 10 = []) (h₁₂ : s 12 = []) :
    run (one n W) s = Function.update (Function.update s 1 rest) 2
      (s 2 ++ frame (atWire ws i)) := by
  let a := Function.update (Function.update s (6 : Fin 42) (s 6 ++ unary i)) 1 rest
  have ha' : a 6 = unary i := by simp [a,h₆]
  have hw' := run_wire n W i ws a hi hw hne (by simp [a,hb]) ha' (by simp [a,h₉]) (by simp [a,h₁₀])
  have hm : atWire ws i ∈ ws := by
    unfold atWire
    have h0 : 0 < ws.length := List.length_pos_iff.mpr hne
    split <;> rename_i h <;>
      first | rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem ..
            | rw [List.getD_eq_getElem _ _ h0]; exact List.getElem_mem ..
  let b := Function.update a (7 : Fin 42) (a 7 ++ atWire ws i)
  have hf := run_frmN (by decide : (2 : Fin 42) ≠ 7) n b (by simp [b,a,h₇,hw _ hm])
  rw [one,run_seq,run_rdN (by decide) (by decide) (by decide) _ _ _ _ ha h₁₂ (by simp [unary];omega)]
  change run (wire n W ⨾ frmN 2 7 n ⨾ .prim (.clear 6)) a = _
  rw [run_seq,hw']
  change run (frmN 2 7 n ⨾ .prim (.clear 6)) b = _
  rw [run_seq,hf,run_prim]
  funext q
  by_cases h1 : q = 1
  · subst q; simp [b,a,Prim.apply]
  by_cases h2 : q = 2
  · subst q; simp [b,a,h₇,Prim.apply]
  by_cases h6 : q = 6
  · subst q; simp [h₆,Prim.apply]
  by_cases h7 : q = 7
  · subst q; simp [h₇,Prim.apply]
  · simp [b,a,h1,h2,h6,h7,Prim.apply]

def rows (n W v : ℕ) : Prog 42 := rep 2 (one n W) v

theorem run_rows (n W : ℕ) (ws : List (List Bool)) (hw : ∀ w ∈ ws, w.length = n) (hne : ws ≠ [])
    (os : List ℕ) (s : Store 42) (hos : ∀ o ∈ os, o ≤ W) (hb : s 8 = encodeTuple ws)
    (ha : s 1 = addresses os) (h₆ : s 6 = []) (h₇ : s 7 = []) (h₉ : s 9 = [])
    (h₁₀ : s 10 = []) (h₁₂ : s 12 = []) :
    run (rows n W os.length) s = Function.update (Function.update s 1 []) 2
      (s 2 ++ encodeTuple (os.map (atWire ws))) := by
  induction os generalizing s with
  | nil => simp [rows,rep,run_nop,Prog.encodeTuple_nil,addresses] at ha ⊢
           simp [← ha,Function.update_eq_self]
  | cons o os ih =>
    have hstep := run_one n W o ws (addresses os) s (hos _ (by simp)) hw hne hb ha h₆ h₇ h₉ h₁₀ h₁₂
    change run (one n W ⨾ rows n W os.length) s = _
    rw [run_seq,hstep, ih _ (fun i hi => hos _ (by simp [hi])) (by simp [hb]) (by simp)
      (by simp [h₆]) (by simp [h₇]) (by simp [h₉]) (by simp [h₁₀]) (by simp [h₁₂])]
    funext q
    by_cases h : q = 2
    · subst q; simp [Prog.encodeTuple_cons,List.append_assoc]
    by_cases h' : q = 1
    · subst q; simp
    · simp [h,h']

def core (n W v : ℕ) : Prog 42 := rows n W v ⨾ frmN 41 2 (v*(2*n+1))

theorem core_lf (n W v : ℕ) : (core n W v).LoopFree :=
  ⟨lf_rep _ (P := one n W) ⟨lf_rdN ..,lf_wire ..,lf_frmN ..,trivial⟩ _,lf_frmN ..⟩

theorem core_cf (n W v : ℕ) : (core n W v).CoinFree := by
  have ho : (one n W).CoinFree := by
    have h := cf_rdN (6 : Fin 42) 1 12 (W+1)
    have hr := cf_wire n W
    have hf := cf_frmN (2 : Fin 42) 7 n
    simp only [Prog.CoinFree] at *
    simp [one,Prog.coinFreeB,h,hr,hf]
  have h := cf_rep 2 ho v
  have hf := cf_frmN (41 : Fin 42) 2 (v*(2*n+1))
  simp only [Prog.CoinFree] at *
  simp [core,rows,Prog.coinFreeB,h,hf]

def bound (n W v : ℕ) := 2*(v*(2*W+1)) + 2*(W*(2*n+1)) + 2

noncomputable def machine (n W v : ℕ) :=
  parseM [1,8] (core n W v) (bound n W v + 1) (bound n W v)

theorem run_machine (n W : ℕ) (ws : List (List Bool)) (os : List ℕ)
    (hw : ∀ w ∈ ws, w.length = n) (hne : ws ≠ []) (hlen : ws.length ≤ W)
    (hos : ∀ o ∈ os, o < ws.length) :
    (machine n W os.length).run (encodeTuple [addresses os,encodeTuple ws]) =
      PMF.pure (frame (encodeTuple (os.map fun i => ws.getD i []))) := by
  let s := ld ([1,8] : List (Fin 42)) [addresses os,encodeTuple ws]
  have hbank := Glue.length_encodeTuple_eq ws n hw
  have haddr := Glue.length_encodeTuple_le (os.map unary) W (by
    intro a ha
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
    simpa [unary] using (hos o ho).le.trans hlen)
  rw [List.length_map] at haddr
  change (addresses os).length ≤ _ at haddr
  have hraw : (encodeTuple [addresses os, encodeTuple ws]).length ≤ bound n W os.length := by
    rw [PRFMAC.length_two,hbank]; unfold bound
    have := Nat.mul_le_mul_right (2*n+1) hlen
    omega
  have heq : os.map (atWire ws) = os.map (fun i => ws.getD i []) :=
    List.map_congr_left fun i hi => by simp [atWire,hos i hi]
  have hout := Glue.length_encodeTuple_eq (os.map (fun i => ws.getD i [])) n (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [List.getD_eq_getElem _ _ (hos i hi)]
    exact hw _ (List.getElem_mem ..))
  rw [List.length_map] at hout
  rw [machine, run_parseM _ (by unfold Reserved; decide) _ (core_lf ..) (core_cf ..) _ _ _ rfl
    (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rw [PRFMAC.length_two] at hraw; rcases ht with rfl | rfl <;> omega) hraw]
  change PMF.pure (run (core n W os.length) s 41) = _
  rw [core,run_seq,run_rows n W ws hw hne os s (fun i hi => (hos i hi).le.trans hlen)
    (by simp [s,ld,updApp]) (by simp [s,ld,updApp]) (by simp [s,ld,updApp]) (by simp [s,ld,updApp])
    (by simp [s,ld,updApp]) (by simp [s,ld,updApp]) (by simp [s,ld,updApp]), heq,
    run_frmN (by decide : (41 : Fin 42) ≠ 2) _ _ (by simpa [s,ld,updApp] using hout.le)]
  simp [s,ld,updApp]

theorem deterministic_machine (n W v : ℕ) : (machine n W v).Deterministic := by
  apply Kit.deterministic_machineC (XProg.prog (parseP _ _ _))
  have h := core_cf n W v
  have hr := cf_rdL (0 : Fin 42) 39 (bound n W v+1) ([1,8] : List (Fin 42))
  change (parseP _ _ _).CoinFree
  simp only [Prog.CoinFree] at *
  simp [parseP, Prog.coinFreeB, h, hr]

theorem cost_machine (n W v : ℕ) :
    (machine n W v).cost ≤ GGMHM.KM * (bound n W v + 2*(8*(bound n W v+1)+2) +
      (v*(8*(W+1)+2 + (W*(2*n+5)+3*n+8) + (5*n+2) + 1)+1 + (5*(v*(2*n+1))+2))+2)^2 := by
  apply (cost_parseM_le [1,8] (core_lf ..) _ _).trans
  apply le_of_eq
  simp only [core,rows,one,pcount,pcount_rep,pcount_rdN,count_wire,pcount_frmN,List.length_cons,List.length_nil]
  ring

end Foundations.Yao.OutputRoute
