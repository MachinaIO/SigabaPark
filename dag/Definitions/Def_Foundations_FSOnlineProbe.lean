import Definitions.Def_Foundations_FSSoundDispatch
import Definitions.Def_Foundations_FSCacheTape
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! # Online verifier call selection on the lazy ROM table
The tape checks the input cap and scans the serialized table before a verifier
challenge is requested. Its single output bit decides whether the external
challenge belongs at this address, including oversized and repeated queries. -/
namespace Foundations.FSOnlineProbe
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GlueP GGMHM
open FSCacheTape
def probe (cap m n : ℕ) : Prog 42 :=
  .prim (.copy 11 10) ⨾ dropL 11 cap ⨾ .ifBlank 11
    (.prim (.copy 12 1) ⨾ scanL (bound n) m ⨾
      .ifBlank 18 (.prim (.snoc 41 true)) (.prim (.snoc 41 false)))
    (.prim (.snoc 41 false))
theorem shape (cap m n : ℕ) : (probe cap m n).LoopFree ∧ (probe cap m n).CoinFree := by
  have a := cf_scanL (bound n) m
  have b := cf_dropL (11 : Fin 42) cap
  simp only [CoinFree] at *
  simp [probe,LoopFree,coinFreeB,lf_scanL,lf_dropL,a,b]
noncomputable def machine (cap m n : ℕ) := parseM [10,1] (probe cap m n) (bound n) (bound n)
theorem law (h : ROM.Params) (m n : ℕ) (s : ROM.State) (x : Word) (hm : s.table.length≤m)
    (hx : x.length≤n) (ht : (wire s.table).length≤n) :
    (machine h.maxInput m n).run (encodeTuple [x,wire s.table])=PMF.pure [FSHistorySound.fresh h (0,x) s] := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> unfold bound <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil,bound];omega)]
  let u := (Prim.copy (11:Fin 42) 10).apply (ld [10,1] [x,wire s.table])
  let v := Function.update u (11:Fin 42) (x.drop h.maxInput)
  change PMF.pure (run (probe h.maxInput m n) _ 41)=_
  simp only [probe,run_seq,run_prim,run_dropL,run_ifBlank]
  change PMF.pure ((if v 11=[] then (_ : Store 42) else _) 41)=_
  have len : (v 11=[]) ↔ x.length≤h.maxInput := by simp [v]
  by_cases ok : x.length≤h.maxInput
  · rw [if_pos (len.mpr ok)]
    let a := (Prim.copy (12:Fin 42) 1).apply v
    have he (e) (mem : e ∈ tagged s.table) : EntOK (bound n) e := by
      have hb : (GGM.encE e).length≤n :=
        (Cascade.PacketRoute.field_len _ _ (List.mem_map_of_mem mem)).trans ht
      unfold EntOK bound;omega
    change PMF.pure ((if run (scanL (bound n) m) a 18=[] then (Prim.snoc 41 true).apply (run (scanL (bound n) m) a) else (Prim.snoc 41 false).apply (run (scanL (bound n) m) a)) 41)=_
    rw [run_scanL (bound n) m (tagged s.table) a (by simpa [tagged] using hm) rfl rfl rfl rfl rfl rfl rfl he]
    have vals := scanEff_lookup (tagged s.table) a (by rfl)
    rw [show a 10=x from rfl,lookup] at vals
    have out := scanEff_other (tagged s.table) a (41 : Fin 42) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    cases hit : s.table.lookup x with
    | none =>
      simp only [hit,Option.map_none,Prod.mk.injEq] at vals
      simp [vals.1,Prim.apply,out,FSHistorySound.fresh,ok,hit];rfl
    | some y =>
      simp only [hit,Option.map_some,Prod.mk.injEq] at vals
      simp [vals.1,Prim.apply,out,FSHistorySound.fresh,ok,hit];rfl
  · rw [if_neg (fun eq => ok (len.mp eq))]
    simp [FSHistorySound.fresh,ok,Prim.apply];rfl

theorem cost (cap m n : ℕ) : (machine cap m n).cost≤KM*(500*(m+1)*(bound n+1)+cap*4)^2 := by
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [probe,pcount,pcount_scanL,pcount_dropL];nlinarith
end Foundations.FSOnlineProbe
