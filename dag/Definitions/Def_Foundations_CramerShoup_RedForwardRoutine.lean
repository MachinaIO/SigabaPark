import Definitions.Def_Foundations_CramerShoup_RedFixedExchange
import Definitions.Def_Foundations_CramerShoup_RedForwardEnc

/-! # External encryption on the common forwarding layout -/
namespace Foundations.CSM.ForwardRoutine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState
variable (C : CramerShoup.Comp)

def limit := Te C

noncomputable def reply (nested : Bool) (s : Data) (q a : Word) :=
  let z := ReturnEnc.update s (EncArgs.mark s (CPACipher.lorPair C.pC false q)) (a.take (limit C))
  (z.1,packet nested z.2)

noncomputable def routine (nested : Bool) (Mc : Machine)
    (hm : (ForwardEnc.prepare C nested).tapes ≤ Mc.tapes) (hn : (machine C ReturnEnc.code).tapes ≤ Mc.tapes)
    (B : ℕ) := ExchangeRoutine.routine C (0 : Fin 2) Mc _ _ hm hn (inspectCap C) (limit C) B false

theorem runs {T : Type} (O : Fin 2 × Word → StateT T PMF Word) (nested : Bool) (Mc : Machine)
    (hm : (ForwardEnc.prepare C nested).tapes ≤ Mc.tapes) (hn : (machine C ReturnEnc.code).tapes ≤ Mc.tapes)
    (B : ℕ) (hB : 4*nn C+4 ≤ B) (ht : (ForwardEnc.prepare C nested).time ≤ B)
    (ht' : (machine C ReturnEnc.code).time ≤ B) (s : Data) (q : Word) (hs : QueryState.Fits C s)
    (hdom : C.pC.msgLens = C.p.msgLens) :
    let x := q.take (inspectCap C+1)
    Relay.FwdRuns O (routine C nested Mc hm hn B) (Inline.layout q [] (packet nested s))
      (fun u => (O (0,x) u).map fun (a,v) => (Inline.layout q (reply C nested s x a).1 (reply C nested s x a).2,v)) := by
  intro x
  let st := packet nested s
  let p := EncArgs.mark s (CPACipher.lorPair C.pC false x)
  have hst := QueryState.size C nested s hs
  change st.length ≤ 600*Sz C at hst
  have hp := LocalEncrypt.mark_bound C s (CPACipher.lorPair C.pC false x) hs
  change p.length ≤ 300*Sz C at hp
  have hcap := inspectCap_le C
  have hq : x.length < Nb C := (List.length_take_le ..).trans_lt (by omega)
  have hlim : CommitQuery.limit C (limit C) = limit C := by
    unfold CommitQuery.limit; apply Nat.min_eq_left; unfold limit nn Nb Sz; omega
  have ha (a : Word) : (a.take (limit C)).length ≤ Sz C := (List.length_take_le ..).trans (by unfold limit Sz; omega)
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  apply FixedExchange.step C O (0 : Fin 2) Mc _ _ hm hn (inspectCap C) (limit C) B q st x
    (encodeTuple [p,st]) (by unfold nn; omega) (by unfold nn Nb; omega) hB ht ht'
  · change (encodeTuple [st,x]).length ≤ B; simp [encodeTuple_cons,encodeTuple_nil]; unfold nn Nb at *; omega
  · exact ForwardEnc.run C nested s x hs hq hdom
  · unfold nn; omega
  · simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega
  · intro a; rw [hlim]; exact ReturnEnc.run C nested s p _ hs hp (ha a)
  · intro a; exact EncRoutine.fits_output C nested s p _ hs hp (ha a)

theorem resources (nested : Bool) (Mc : Machine)
    (hm : (ForwardEnc.prepare C nested).tapes ≤ Mc.tapes) (hn : (machine C ReturnEnc.code).tapes ≤ Mc.tapes)
    (B Y : ℕ) (hY : 1 ≤ Y) (hN : nn C ≤ Y) (hB : B ≤ Y)
    (hp : (ForwardEnc.prepare C nested).cost ≤ Y) (hr : (machine C ReturnEnc.code).cost ≤ Y) :
    let R := routine C nested Mc hm hn B
    R.time ≤ 1000000*Y^2 ∧ Fintype.card R.State ≤ 1000000*Y^2 :=
  RedJointCost.exchange C _ Mc _ _ hm hn _ _ B Y false hY hN
    (by have := inspectCap_le C; unfold nn at hN; omega) hB hp hr

end Foundations.CSM.ForwardRoutine
