import Definitions.Def_Foundations_Yao_DecodeScan
import SigabaNeoStd.Machines.Prog.LoadB

/-!
# The Yao decoding tape program

The program consumes the two framed tokens and a fixed-size slice of the candidate
in each round. The first matching token determines the bit. A surviving success
flag and an empty remainder are required before the answer is framed.
-/

namespace Foundations.Yao.DecodeMachine

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM Foundations.Yao.Select Garbling

def getP (n : ℕ) : Prog 42 :=
  .prim (.clear 5) ⨾ .prim (.clear 6) ⨾ .prim (.clear 7) ⨾
  mvL 5 1 (2*n+1) ⨾ mvL 6 1 (2*n+1) ⨾ mvL 7 2 (2*n+1)

def cmpP : Prog 42 :=
  .prim (.eq 7 5 10) ⨾ .prim (.eq 7 6 11) ⨾
    .ifBit 10 (.prim (.snoc 8 false))
      (.ifBit 11 (.prim (.snoc 8 true)) (.prim (.clear 9)))

def rowP (n : ℕ) : Prog 42 := getP n ⨾ cmpP

private theorem get_fields {n : ℕ} {u : Pair} {keys : List Bool} (s : Store 42)
    (h : u.1.length = n ∧ u.2.length = n)
    (h1 : s 1 = frame u.1 ++ (frame u.2 ++ keys)) :
    let t := run (getP n) s
    t 1 = keys ∧ t 2 = (s 2).drop (2*n+1) ∧ t 5 = frame u.1 ∧ t 6 = frame u.2 ∧
      t 7 = (s 2).take (2*n+1) ∧ t 8 = s 8 ∧ t 9 = s 9 ∧ t 41 = s 41 := by
  have hx : (frame u.1).length = 2*n+1 := by simp [h]
  have hy : (frame u.2).length = 2*n+1 := by simp [h]
  have ea : ∀ r, (frame u.1 ++ r).take (2*n+1) = frame u.1 := fun r => by rw [← hx,List.take_left]
  have da : ∀ r, (frame u.1 ++ r).drop (2*n+1) = r := fun r => by rw [← hx,List.drop_left]
  have eb : ∀ r, (frame u.2 ++ r).take (2*n+1) = frame u.2 := fun r => by rw [← hy,List.take_left]
  have db : ∀ r, (frame u.2 ++ r).drop (2*n+1) = r := fun r => by rw [← hy,List.drop_left]
  simp [getP,run_seq,run_prim,Prim.apply,run_mvL (by decide : (5:Fin 42) ≠ 1),
    run_mvL (by decide : (6:Fin 42) ≠ 1),run_mvL (by decide : (7:Fin 42) ≠ 2),
    h1,ea,da,eb,db,Function.update_apply]

/-- Tape 8 accumulates output bits, tape 9 is nonempty until a comparison fails. -/
private def finish (s : Store 42) : List Bool :=
  if s 2 = [] ∧ s 9 ≠ [] then s 8 else []

private theorem cmp_fields (s : Store 42) :
    let t := run cmpP s
    t 1 = s 1 ∧ t 2 = s 2 ∧ t 41 = s 41 ∧
      t 8 = (if s 7 = s 5 then s 8 ++ [false] else if s 7 = s 6 then s 8 ++ [true] else s 8) ∧
      t 9 = (if s 7 = s 5 ∨ s 7 = s 6 then s 9 else []) := by
  by_cases h : s 7 = s 5 <;> by_cases h' : s 7 = s 6 <;>
    simp_all [cmpP,run_seq,run_prim,Prim.apply,run_ifBit,hd,Function.update_apply]

theorem run_rows (n : ℕ) (us : List Pair) (s : Store 42) (hg : good n us)
    (hk : s 1 = encodeTuple (flat us)) :
    let t := run (rep 8 (rowP n) us.length) s
    t 41 = s 41 ∧ finish t =
      (if s 9 = [] then [] else ((DecodeScan.scan n us (s 2)).map (s 8 ++ ·)).getD []) := by
  induction us generalizing s with
  | nil =>
    simp [rep,finish,DecodeScan.scan]
    split_ifs <;> simp_all
  | cons u us ih =>
    let t := run (getP n) s
    let v := run cmpP t
    have h1 := get_fields s (hg u (by simp)) (keys := encodeTuple (flat us))
      (by simpa [flat,encodeTuple_cons,List.append_assoc] using hk)
    have h2 := cmp_fields t
    obtain ⟨ht1,ht2,ht5,ht6,ht7,ht8,ht9,ht41⟩ := h1
    obtain ⟨hv1,hv2,hv41,hv8,hv9⟩ := h2
    change t 1 = _ at ht1
    change v 1 = _ at hv1
    have next := ih v (fun u hu => hg u (by simp [hu])) (hv1.trans ht1)
    change (run (rep 8 (rowP n) us.length) v) 41 = _ ∧ _ at next
    simp only [List.length_cons,rep,run_seq,rowP]
    change (run (rep 8 (rowP n) us.length) v) 41 = _ ∧ _
    refine ⟨next.1.trans (hv41.trans ht41), ?_⟩
    change finish (run (rep 8 (rowP n) us.length) v) = _
    rw [next.2]
    change v 8 = _ at hv8
    change v 9 = _ at hv9
    change v 2 = _ at hv2
    rw [hv8,hv9,hv2]
    change t 7 = _ at ht7
    simp only [t] at *
    rw [ht7,ht5,ht6,ht2,ht8,ht9]
    by_cases ha : (s 2).take (2*n+1) = frame u.1 <;>
      by_cases hb : (s 2).take (2*n+1) = frame u.2 <;>
      cases hrest : DecodeScan.scan n us ((s 2).drop (2*n+1)) <;>
      by_cases hs : s 9 = [] <;>
      simp_all [DecodeScan.scan,List.append_assoc]


private theorem scan_len (n : ℕ) (us : List Pair) (Y bs : List Bool)
    (h : DecodeScan.scan n us Y = some bs) : bs.length = us.length := by
  induction us generalizing Y bs with
  | nil =>
    simp only [DecodeScan.scan] at h
    split at h <;> simp_all
  | cons u us ih =>
    simp only [DecodeScan.scan] at h
    cases hr : DecodeScan.scan n us (Y.drop (2*n+1)) with
    | none => split_ifs at h <;> simp [hr] at h
    | some xs =>
      have hl := ih _ _ hr
      split_ifs at h <;> simp [hr] at h <;> subst_vars <;> simp [hl]

def reject : Prog 42 := .prim (.snoc 41 false)

def emit (v : ℕ) : Prog 42 :=
  .ifBlank 2 (.ifBlank 9 reject (frmN 41 8 (v+1))) reject

private theorem run_emit (v : ℕ) (s : Store 42) (h41 : s 41 = [])
    (hl : (finish s).length ≤ v+1) :
    run (emit v) s 41 = encodeTuple [finish s] := by
  by_cases h2 : s 2 = [] <;> by_cases h9 : s 9 = []
  all_goals simp [emit,run_ifBlank,h2,h9,finish,reject,run_prim,Prim.apply,h41,
    encodeTuple_single] at hl ⊢
  rw [run_frmN (by decide : (41:Fin 42) ≠ 8) _ _ hl]
  simp [h41]

def core (n v : ℕ) : Prog 42 :=
  unpack n v ⨾ .prim (.snoc 8 true) ⨾ .prim (.snoc 9 true) ⨾
    rep 8 (rowP n) v ⨾ emit v

private theorem run_core (n v : ℕ) (pw : List Bool) (us : List Pair) (Y : List Bool)
    (hu : us.length = v) (hg : good n us) :
    let s := ld ([3,4,2] : List (Fin 42)) [pw, encodeTuple (us.map pair),Y]
    run (core n v) s 41 = encodeTuple [((DecodeScan.scan n us Y).map (true :: ·)).getD []] := by
  intro s
  let t := Function.update (Function.update s 1 (s 1 ++ encodeTuple (flat us))) 4 []
  let v0 := Function.update (Function.update t 8 (t 8 ++ [true])) 9 (t 9 ++ [true])
  have hr := run_rows n us v0 hg (by simp [v0,t,s,ld,updApp])
  rw [hu] at hr
  let fin := run (rep 8 (rowP n) v) v0
  obtain ⟨h41,hout⟩ := hr
  change fin 41 = v0 41 at h41
  change finish fin = _ at hout
  simp [v0,t,s,ld,updApp] at h41 hout
  have hlen : (finish fin).length ≤ v+1 := by
    rw [hout]
    cases hs : DecodeScan.scan n us Y with
    | none => simp
    | some bs => simp [scan_len _ _ _ _ hs,hu]
  have h1 := run_unpack n us s hg (by simp [s,ld,updApp])
  rw [hu] at h1
  simp only [core,run_seq,h1,run_prim,Prim.apply]
  change (emit v).run fin 41 = _
  rw [run_emit _ _ h41 hlen,hout]

theorem core_lf (n v : ℕ) : (core n v).LoopFree :=
  ⟨lf_rep _ (DHM.lf_unframeN ..) _,trivial,trivial,lf_rep _ (P := rowP n)
    ⟨⟨trivial,trivial,trivial,lf_mvL ..,lf_mvL ..,lf_mvL ..⟩,
      trivial,trivial,⟨trivial,trivial,trivial⟩⟩ _,
    ⟨⟨trivial,lf_frmN ..⟩,trivial⟩⟩

private theorem row_cf (n : ℕ) : (rowP n).CoinFree := by
  have h1 := cf_mvL (5 : Fin 42) 1 (2*n+1)
  have h2 := cf_mvL (6 : Fin 42) 1 (2*n+1)
  have h3 := cf_mvL (7 : Fin 42) 2 (2*n+1)
  simp only [Prog.CoinFree] at *
  simp [rowP,getP,cmpP,Prog.coinFreeB,h1,h2,h3]

theorem core_cf (n v : ℕ) : (core n v).CoinFree := by
  have h := cf_rep (1 : Fin 42) (DHM.cf_unframeN (1 : Fin 42) 4 (pairLen n)) v
  have hr := cf_rep (8 : Fin 42) (row_cf n) v
  have he := cf_frmN (41 : Fin 42) 8 (v+1)
  simp only [Prog.CoinFree] at *
  simp [core,unpack,emit,reject,Prog.coinFreeB,h,hr,he]

/-- The exact primitive-input length when the candidate is the right size. -/
def cap (pw : List Bool) (n v : ℕ) :=
  2*pw.length + 2*(v*(2*pairLen n+1)) + 2*(v*(2*n+1))+3

/-- The bounded loader reads at most one bit past the cap. The copy-and-drop
test handles the overlong case before any tuple parsing. -/
def program (L n v : ℕ) : Prog 42 :=
  .prim (.copy 1 0) ⨾ dropL 1 L ⨾ .ifBlank 1 (parseP [3,4,2] (core n v) (L+1)) reject

theorem program_lf (L n v : ℕ) : (program L n v).LoopFree :=
  ⟨trivial,lf_dropL ..,lf_parseP _ (core_lf ..) _,trivial⟩

theorem program_cf (L n v : ℕ) : (program L n v).CoinFree := by
  have h := cf_dropL (1 : Fin 42) L
  have hr := cf_rdL (0 : Fin 42) 39 (L+1) ([3,4,2] : List (Fin 42))
  have hc := core_cf n v
  simp only [Prog.CoinFree] at *
  simp [program,parseP,reject,Prog.coinFreeB,h,hr,hc]

noncomputable def machine (pw : List Bool) (n v : ℕ) : Machine :=
  let L := cap pw n v
  (XProg.prog (program L n v)).toMachineB 0 41 L

theorem deterministic_machine (pw : List Bool) (n v : ℕ) : (machine pw n v).Deterministic :=
  XProg.deterministic_toMachineB (.prog (program (cap pw n v) n v)) (program_cf ..) _ _ _

private theorem run_guard (L n v : ℕ) (x : List Bool) :
    run (program L n v) (inputStore 0 (x.take (L+1))) 41 =
      if x.length ≤ L then run (parseP [3,4,2] (core n v) (L+1)) (inputStore 0 x) 41
      else encodeTuple [[]] := by
  let s := inputStore (0 : Fin 42) (x.take (L+1))
  have hset : run (.prim (.copy 1 0) ⨾ dropL 1 L) s = Function.update s 1 ((s 0).drop L) := by
    simp [run_seq,run_prim,Prim.apply,run_dropL]
  simp only [program,run_seq]
  change (Prog.ifBlank 1 _ _).run ((dropL 1 L).run ((Prog.prim (.copy 1 0)).run s)) 41 = _
  simp only [run_seq] at hset
  rw [hset]
  by_cases hx : x.length ≤ L
  · have ht : x.take (L+1) = x := List.take_of_length_le (by omega)
    have hd : (s 0).drop L = [] := by simp [s,inputStore,ht,List.drop_eq_nil_of_le hx]
    have he : Function.update s 1 [] = s := Function.update_eq_self_iff.mpr (by simp [s,inputStore])
    rw [hd,he]
    simp [run_ifBlank,s,inputStore,ht,hx]
  · have hd : (s 0).drop L ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [s,inputStore,List.length_take,List.length_drop] at this
      omega
    simp [run_ifBlank,hd,hx,reject,run_prim,Prim.apply,s,inputStore,encodeTuple_single]


theorem run_decode {p : Params} {ι κ : ℕ} (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hf : IsCircuit p f) (ρ : Rand p κ) (Y : List Bool) :
    let d := (garbleFn p ι F f ρ).2.2
    (machine (paramsWord p) (κ+1) p.outputs).run (encodeTuple [paramsWord p,d,Y]) =
      PMF.pure (encodeTuple [decodeFn p d Y]) := by
  let pw := paramsWord p
  let n := κ + 1
  let v := p.outputs
  let us := f.outs.map (wirePair ρ)
  let d := encodeTuple (us.map pair)
  let input := encodeTuple [pw,d,Y]
  let L := cap pw n v
  have hd : d = (garbleFn p ι F f ρ).2.2 := by
    simp only [d,us,List.map_map]
    rfl
  have hu : us.length = v := by simpa [us,v] using hf.2.2.1
  have hg := good_wires ρ f.outs hf.2.2.2
  have hdl : d.length = v*(2*pairLen n+1) := by
    change (encodeTuple (us.map pair)).length = _
    rw [Glue.length_encodeTuple_eq _ (pairLen n) (fun w hw => by
      obtain ⟨u,hm,rfl⟩ := List.mem_map.mp hw
      exact Select.pair_length (hg u hm)),List.length_map,hu]
  dsimp only
  rw [← hd]
  change ((XProg.prog (program L n v)).toMachineB 0 41 L).run input =
    PMF.pure (encodeTuple [decodeFn p d Y])
  rw [XProg.run_toMachineB (.prog (program L n v)) (wf_of_lf _ (program_lf ..)),
    Kit.law_eq_run_flat_of_coinFree (.prog (program L n v)) (program_cf ..),PMF.pure_map]
  change PMF.pure (run (program L n v) (inputStore 0 (input.take (L+1))) 41) = _
  rw [run_guard]
  by_cases hb : input.length ≤ L
  · rw [if_pos hb]
    let ws := [pw,d,Y]
    have hB : ∀ w ∈ ws, w.length < L+1 := by
      intro w hw
      simp only [ws,List.mem_cons,List.not_mem_nil,or_false] at hw
      simp [input, PRFMAC.length_three] at hb
      rcases hw with rfl | rfl | rfl <;> omega
    have hp := run_parseM [3,4,2] (by unfold Reserved; decide) (core n v) (core_lf ..) (core_cf ..)
      (L+1) L ws rfl hB hb
    rw [parseM,GGMHM.run_pM _ (lf_parseP _ (core_lf ..) _) (by
      have hrd := cf_rdL (0 : Fin 42) 39 (L+1) ([3,4,2] : List (Fin 42))
      have hco := core_cf n v
      simp only [Prog.CoinFree] at *
      simp [parseP,Prog.coinFreeB,hrd,hco]) _ _ hb] at hp
    exact hp.trans (congrArg PMF.pure ((run_core n v pw us Y hu hg).trans (by
      rw [DecodeScan.decodeFn_scan p n us Y hu hg])))
  · rw [if_neg hb, hd, decodeFn_length_guard p ι κ F f hf ρ Y]
    intro heq
    apply hb
    simp [input,L,cap,PRFMAC.length_three,hdl,heq,n,v]

/-- Primitive count of the complete guarded decoder, including the field parser. -/
theorem count_program (L n v : ℕ) :
    pcount (program L n v) =
      1 + (L+1) + (3*(8*(L+1)+2)+1 +
      ((v*(3*pairLen n+1)+1) + 2 + (v*(3+3*(2*(2*n+1)+1)+7)+1) +
        ((1 + (5*(v+1)+2)+1)+1+1)) + 2) := by
  simp [program,parseP,core,unpack,rowP,getP,cmpP,emit,reject,pcount,pcount_dropL,
    pcount_rdL,pcount_rep,DHM.pcount_unframeN,pcount_mvL,pcount_frmN]
  ring


/-- A uniform polynomial bound including the bounded loader's control states. -/
theorem cost_machine (pw : List Bool) (n v : ℕ) :
    let L := cap pw n v
    let c := pcount (program L n v)
    let S := 60*c + (L+3)+2
    (machine pw n v).cost ≤ (2*(L+1)+2) + c*(2*((L+1)+c)+5) +
      (2*((L+1)+c)+2) + 6*S*3^42*(4+4*42+S) := by
  intro L c S
  let P := program L n v
  have hlf := program_lf L n v
  have hb (j : Fin 42) : Prog.inputBound 0 (L+1) j ≤ L+1 := by
    simp [Prog.inputBound,Function.update_apply]; split_ifs <;> omega
  have ht := Prog.timeBoundT_le_pcount P hlf _ hb
  have hlen := Prog.lenBoundT_le_pcount P hlf _ hb (41 : Fin 42)
  have hsize := GGMRoutine.size_le_pcount42 P hlf
  have hS : P.size + (L+3)+2 ≤ S := by dsimp [S,c,P] at *; omega
  have he := (MLoop.entryBits_le 42 (P.size+(L+3)+2)).trans (Nat.add_le_add_left hS _)
  change ((XProg.prog P).toMachineB 0 41 L).cost ≤ _
  rw [Machine.cost,XProg.time_toMachineB,XProg.totalTimeB,XProg.descLen_toMachineB,
    XProg.card_state,XProg.size_prog]
  apply Nat.add_le_add
  · change _ + timeBoundT P _ + (2 * lenBoundT P _ 41 + 2) ≤ _
    change timeBoundT P _ ≤ c*(2*((L+1)+c)+5) at ht
    change lenBoundT P _ 41 ≤ (L+1)+c at hlen
    omega
  · simp only [pow_zero,Nat.mul_one]
    gcongr

end Foundations.Yao.DecodeMachine
