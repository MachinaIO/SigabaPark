import Definitions.Def_Foundations_Yao_LawsC
import Definitions.Def_Foundations_LamportSelect
import Definitions.Def_Foundations_DH_Machines

/-!
# Tape machines for Yao Encode and Reverse

The two algorithms select a token from each nested pair. A loop-free program removes
the frame around each pair, reuses the Lamport two-key selector, and frames its result.
Encode first prepends the constant wire's true bit to the input.
-/

namespace Foundations.Yao.Select

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.ElGamalM Garbling

abbrev Pair := List Bool × List Bool

def pair (u : Pair) := encodeTuple [u.1,u.2]

def flat (us : List Pair) := us.flatMap (fun u => [u.1,u.2])

def good (n : ℕ) (us : List Pair) := ∀ u ∈ us, u.1.length = n ∧ u.2.length = n

def pairLen (n : ℕ) := 2*n + 2*n + 2

def unpack (n v : ℕ) : Prog 42 := rep 1 (DHM.unframeN 1 4 (pairLen n)) v

theorem pair_length {n : ℕ} {u : Pair} (h : u.1.length = n ∧ u.2.length = n) :
    (pair u).length = pairLen n := by simp [pair, PRFMAC.length_two, h, pairLen]

private theorem enc_append (xs ys : List (List Bool)) :
    encodeTuple (xs ++ ys) = encodeTuple xs ++ encodeTuple ys := by
  induction xs with
  | nil => simp [encodeTuple_nil]
  | cons a xs ih => simp [encodeTuple_cons, ih, List.append_assoc]

theorem run_unpack (n : ℕ) (us : List Pair) (s : Store 42) (hg : good n us)
    (hs : s 4 = encodeTuple (us.map pair)) :
    run (unpack n us.length) s =
      Function.update (Function.update s 1 (s 1 ++ encodeTuple (flat us))) 4 [] := by
  induction us generalizing s with
  | nil =>
    simp only [List.map_nil, encodeTuple_nil] at hs
    simp only [unpack, rep, List.length_nil, run_nop, flat, List.flatMap_nil, encodeTuple_nil,
      List.append_nil, Function.update_eq_self]
    rw [← hs, Function.update_eq_self]
  | cons u us ih =>
    have hu := pair_length (hg u (by simp))
    have h1 := DHM.run_unframeN (by decide : (1 : Fin 42) ≠ 4) (pair u)
      (encodeTuple (us.map pair)) s (by simpa [encodeTuple_cons] using hs)
    rw [hu] at h1
    simp only [unpack, List.length_cons, rep, run_seq]
    rw [h1, ← unpack, ih _ (fun x hx => hg x (by simp [hx])) (by simp)]
    have he : encodeTuple (flat (u :: us)) = pair u ++ encodeTuple (flat us) :=
      enc_append [u.1,u.2] (flat us)
    rw [he]
    funext i
    by_cases hi : i = 4 <;> by_cases hj : i = 1 <;>
      simp [Function.update_apply, hi, hj, List.append_assoc]

private theorem select_zip (us : List Pair) (bits : List Bool) (hl : us.length = bits.length) :
    Lamport.selectKeys (flat us) bits = List.zipWith pick (us.map pair) bits := by
  induction us generalizing bits with
  | nil => simp_all [flat, Lamport.selectKeys]
  | cons u us ih =>
    cases bits with
    | nil => simp at hl
    | cons b bs =>
      have ht := ih bs (by simpa using hl)
      change Lamport.selectKeys (u.1 :: u.2 :: flat us) (b :: bs) = _
      rw [LamportSelect.select_cons, ht]
      simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq, and_true]
      unfold pick pair
      rw [decodeArgs_encodeTuple' (n := 2) [u.1,u.2] rfl]
      cases b <;> rfl

private theorem flat_len (us : List Pair) : (flat us).length = 2 * us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    change (flat us).length + 1 + 1 = _
    rw [ih, List.length_cons]; omega

private theorem flat_good {n : ℕ} {us : List Pair} (h : good n us) :
    ∀ x ∈ flat us, x.length = n := by
  intro x hx
  obtain ⟨u,hu,hx⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (h u hu).1
  · exact (h u hu).2

def prepare (enc : Bool) : Prog 42 :=
  if enc then .prim (.cons 2 true) else Prog.nop 2

def bitsFor (enc : Bool) (x : List Bool) := if enc then true :: x else x

private theorem run_prepare (enc : Bool) (s : Store 42) :
    run (prepare enc) s = Function.update s 2 (bitsFor enc (s 2)) := by
  cases enc <;> simp [prepare, bitsFor, run_nop, run_prim, Prim.apply]

def core (enc : Bool) (n v : ℕ) : Prog 42 :=
  prepare enc ⨾ unpack n v ⨾ LamportSelect.core n v

theorem core_lf (enc : Bool) (n v : ℕ) : (core enc n v).LoopFree := by
  have hp : (prepare enc).LoopFree := by cases enc <;> trivial
  exact ⟨hp, lf_rep _ (DHM.lf_unframeN ..) _, LamportSelect.core_lf ..⟩

theorem core_cf (enc : Bool) (n v : ℕ) : (core enc n v).CoinFree := by
  have hp : (prepare enc).CoinFree := by cases enc <;> rfl
  have hu := cf_rep (1 : Fin 42) (DHM.cf_unframeN (1 : Fin 42) 4 (pairLen n)) v
  have hc := LamportSelect.core_cf n v
  simp only [Prog.CoinFree] at hp hu hc ⊢
  simp [core, unpack, Prog.coinFreeB, hp, hu, hc]

def inputBound (pw : List Bool) (n v : ℕ) :=
  2*pw.length + 2*(v*(2*pairLen n + 1)) + 2*v + 3

noncomputable def machine (enc : Bool) (pw : List Bool) (n v : ℕ) : Machine :=
  parseM [3,4,2] (core enc n v) (inputBound pw n v + 1) (inputBound pw n v)

theorem run_machine (enc : Bool) (pw : List Bool) (n v : ℕ) (us : List Pair) (x : List Bool)
    (hu : us.length = v) (hx : (bitsFor enc x).length = v) (hg : good n us) :
    (machine enc pw n v).run (encodeTuple [pw,encodeTuple (us.map pair),x]) =
      PMF.pure (encodeTuple [encodeTuple (List.zipWith pick (us.map pair) (bitsFor enc x))]) := by
  let s := ld ([3,4,2] : List (Fin 42)) [pw,encodeTuple (us.map pair),x]
  have he := Glue.length_encodeTuple_eq (us.map pair) (pairLen n) (by
    intro w hw
    obtain ⟨u,hm,rfl⟩ := List.mem_map.mp hw
    exact pair_length (hg u hm))
  rw [List.length_map, hu] at he
  have hxl : x.length ≤ v := by cases enc <;> simp_all [bitsFor] <;> omega
  have hbound : (encodeTuple [pw,encodeTuple (us.map pair),x]).length ≤ inputBound pw n v := by
    rw [inputBound, PRFMAC.length_three, he]; omega
  rw [machine, run_parseM _ (by unfold Reserved; decide) _ (core_lf ..) (core_cf ..) _ _ _ rfl
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> unfold inputBound <;> omega) hbound]
  let s1 := Function.update s 2 (bitsFor enc (s 2))
  have hb : s1 2 = bitsFor enc x := by simp [s1,s,ld,updApp]
  have hun := run_unpack n us s1 hg (by simp [s1,s,ld,updApp])
  rw [hu] at hun
  let s2 := Function.update (Function.update s1 1 (s1 1 ++ encodeTuple (flat us))) 4 []
  have hr := LamportSelect.run_rounds n (bitsFor enc x) (flat us) s2
    (by rw [flat_len,hu,hx]) (flat_good hg) (by simp [s2,s1,s,ld,updApp])
    (by simpa [s2] using hb)
  rw [hx] at hr
  have hs : ∀ a ∈ Lamport.selectKeys (flat us) (bitsFor enc x), a.length = n := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hpos : Lamport.pos i ((bitsFor enc x).getD i false) < (flat us).length := by
      have hi' := List.mem_range.mp hi
      rw [flat_len,hu]
      cases h : (bitsFor enc x).getD i false <;> simp [Lamport.pos] <;> omega
    rw [List.getD_eq_getElem _ _ hpos]
    exact flat_good hg _ (List.getElem_mem ..)
  have hz := Glue.length_encodeTuple_eq _ n hs
  rw [show (Lamport.selectKeys (flat us) (bitsFor enc x)).length = v by simp [Lamport.selectKeys,hx]] at hz
  change PMF.pure (run (core enc n v) s 41) = _
  simp only [core, LamportSelect.core, run_seq, run_prepare]
  rw [hun, hr, run_frmN (by decide : (41 : Fin 42) ≠ 8) _ _ (by simp [s2,s1,s,ld,updApp,hz])]
  simp [s2,s1,s,ld,updApp,encodeTuple_single,select_zip us _ (hu.trans hx.symm)]


theorem deterministic_machine (enc : Bool) (pw : List Bool) (n v : ℕ) :
    (machine enc pw n v).Deterministic := by
  apply Kit.deterministic_machineC (XProg.prog (parseP _ _ _))
  have hc := core_cf enc n v
  have hr := cf_rdL (0 : Fin 42) 39 (inputBound pw n v + 1) ([3,4,2] : List (Fin 42))
  change (parseP _ _ _).CoinFree
  simp only [Prog.CoinFree] at hc hr ⊢
  simp [parseP, Prog.coinFreeB, hr, hc]

theorem cost_machine (enc : Bool) (pw : List Bool) (n v : ℕ) :
    (machine enc pw n v).cost ≤ GGMHM.KM * (inputBound pw n v +
      3*(8*(inputBound pw n v + 1)+2) +
      (1 + (v*(3*pairLen n+1)+1) + (v*(6*(2*n+1)+6)+1 + (5*(v*(2*n+1))+2))) + 2)^2 := by
  have hp : pcount (prepare enc : Prog 42) = 1 := by cases enc <;> rfl
  apply (cost_parseM_le [3,4,2] (core_lf enc n v) _ _).trans
  apply le_of_eq
  simp only [core, unpack, pcount, hp, pcount_rep, DHM.pcount_unframeN,
    LamportSelect.core, LamportSelect.count_rounds, pcount_frmN]
  simp only [List.length_cons, List.length_nil]
  ring

def wirePair {p : Params} {κ : ℕ} (ρ : Rand p κ) (w : ℕ) : Pair :=
  (tokOf (rOf ρ) (kOf ρ) w false, tokOf (rOf ρ) (kOf ρ) w true)

theorem good_wires {p : Params} {κ : ℕ} (ρ : Rand p κ) (ws : List ℕ)
    (hw : ∀ w ∈ ws, w < nW p) : good (κ+1) (ws.map (wirePair ρ)) := by
  intro u hu
  obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hu
  simp [wirePair, tokOf, length_kOf ρ (hw w hm)]

theorem run_encode {p : Params} {ι κ : ℕ} (F : List Bool → List Bool → List Bool)
    (f : Circuit) (ρ : Rand p κ) (x : List Bool) (hx : IsInput p x) :
    let e := (garbleFn p ι F f ρ).2.1
    (machine true (paramsWord p) (κ+1) (p.inputs+1)).run (encodeTuple [paramsWord p,e,x]) =
      PMF.pure (encodeTuple [encodeFn p e x]) := by
  let ws := List.range (p.inputs+1)
  let us := ws.map (wirePair ρ)
  have hu : us.length = p.inputs+1 := by simp [us,ws]
  have h := run_machine true (paramsWord p) (κ+1) (p.inputs+1) us x hu
    (by simpa [bitsFor, IsInput] using congrArg Nat.succ hx) (good_wires ρ ws (by
      intro w hw
      have := List.mem_range.mp hw
      unfold nW; omega))
  have he : us.map pair = ws.map (pairW (tokOf (rOf ρ) (kOf ρ))) := by
    rw [List.map_map]; rfl
  simp only [garbleFn, encodeFn]
  rw [decodeArgs_encodeTuple' _ (by simp)]
  simpa [he, ws, bitsFor] using h

theorem run_reverse {p : Params} {ι κ : ℕ} (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hf : IsCircuit p f) (ρ : Rand p κ) (y : List Bool) (hy : y.length = p.outputs) :
    let d := (garbleFn p ι F f ρ).2.2
    (machine false (paramsWord p) (κ+1) p.outputs).run (encodeTuple [paramsWord p,d,y]) =
      PMF.pure (encodeTuple [reverseFn p d y]) := by
  let us := f.outs.map (wirePair ρ)
  have hu : us.length = p.outputs := by simpa [us] using hf.2.2.1
  have h := run_machine false (paramsWord p) (κ+1) p.outputs us y hu hy
    (good_wires ρ _ hf.2.2.2)
  have he : us.map pair = f.outs.map (pairW (tokOf (rOf ρ) (kOf ρ))) := by
    rw [List.map_map]; rfl
  simp only [garbleFn, reverseFn]
  rw [decodeArgs_encodeTuple' _ (by simp [hf.2.2.1])]
  simpa [he, bitsFor] using h

end Foundations.Yao.Select
