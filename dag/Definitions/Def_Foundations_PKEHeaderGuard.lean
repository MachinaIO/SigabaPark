import Definitions.Def_Foundations_PKEHeaderGate

/-! Complete eligibility program for both data channels, with the raw input
and original private store retained for the selected branch. -/
namespace Foundations.PKE.HeaderGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM EtMR
open HeaderDriver HeaderReplay
open AuthenticatedHeader (Log)

def input (w s : Word) := Function.update (lv [] s) 39 w
def guarded (w s : Word) (b : Bool) := Function.update (input w s) 29 (if b then [true] else [])

def guardP (p : Params) (D Q N T C : ℕ) (enc single : Bool) : Prog 42 :=
  readP N ⨾ .prim (.copy 10 7) ⨾ HeaderRoom.test C (limit enc single T) ⨾ .prim (.copy 0 39) ⨾
  admitP p D Q enc ⨾ .ifBit 9 (.prim (.copy 29 22)) (.prim (.clear 29)) ⨾ keepP [2,29,39]

theorem guard_law (p : Params) (D Q N T C : ℕ) (enc single : Bool) (w pk : Word) (L : Log)
    (hN : (stateWord (pk,L)).length≤N) (hQ : w.length≤Q) (hc : ∀ z∈L,z.1.length≤C) :
    (guardP p D Q N T C enc single).run (input w (stateWord (pk,L))) =
    guarded w (stateWord (pk,L)) (decide (L.length<limit enc single T) && queryOK p D enc w) := by
  let s := loaded (input w (stateWord (pk,L))) pk L
  let v := Function.update s 10 (s 7)
  let t := (HeaderRoom.test C (limit enc single T)).run v
  have h9 : t 9=if L.length<limit enc single T then [true] else [] := by
    simpa [t] using HeaderRoom.result C (limit enc single T) (L.map Prod.fst) v
      (by simp [v,s,loaded,cipherLog]) (by simp [v,s,loaded,input,lv])
      (by intro c ch;obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ch;exact hc z hz)
  have keep (j : Fin 42) (h9 : j≠9) (h10 : j≠10) (h11 : j≠11) (h12 : j≠12) : t j=v j :=
    run_eq_of_preserves _ (HeaderRoom.flags ..).2 (HeaderRoom.preserves C _ j h9 h10 h11 h12) v
  have eq (j : Fin 42) (hj : j=2 ∨ j=21 ∨ j=22 ∨ j=39) :
      t j = input w (stateWord (pk,L)) j := by
    rcases hj with h|h|h|h <;> subst j <;> rw [keep _ (by decide) (by decide) (by decide) (by decide)] <;>
      simp [v,s,loaded]
  have h2 : t 2=stateWord (pk,L) := (eq 2 (by simp)).trans (by simp [input,lv])
  have h39 : t 39=w := (eq 39 (by simp)).trans (by simp [input])
  let u := Function.update t 0 (t 39)
  have hu : (admitP p D Q enc).run u=Function.update u 22 (if queryOK p D enc w then [true] else []) := by
    simpa only [u,Function.update_self,h39] using admit_law p D Q enc u (by simpa [u,h39] using hQ)
      (by simp [u,eq 21 (by simp),input,lv]) (by simp [u,eq 22 (by simp),input,lv])
  simp only [guardP,run_seq,run_prim,Prim.apply]
  rw [read_law _ pk L _ (by simp [input,lv]) (by simp [input,lv]) (by simp [input,lv])
    (by simp [input,lv]) (by simp [input,lv]) hN]
  change (keepP [2,29,39]).run ((.ifBit 9 (.prim (.copy 29 22)) (.prim (.clear 29)) : Prog 42).run
    ((admitP p D Q enc).run u)) = _
  rw [hu,run_ifBit]
  funext i
  rw [run_keepP]
  by_cases hh : L.length<limit enc single T <;> cases hq : queryOK p D enc w <;>
    simp [u,h9,hh,hq,hd,run_prim,Prim.apply] <;>
    by_cases h : i=2 <;> by_cases j : i=29 <;> by_cases k : i=39 <;>
    simp_all [guarded,input,lv]

theorem guard_flags (p : Params) (D Q N T C : ℕ) (enc single : Bool) :
    (guardP p D Q N T C enc single).LoopFree ∧ (guardP p D Q N T C enc single).CoinFree := by
  obtain ⟨hl,hc⟩ := HeaderAdmission.scan_flags (if enc then HeaderAdmission.boundedEnc p Q D else HeaderAdmission.decPatterns Q D)
  exact ⟨⟨(read_flags N).1,trivial,(HeaderRoom.flags ..).1,trivial,hl,⟨trivial,trivial⟩,lf_keepP _⟩,
    cf_seq2 (read_flags N).2 (cf_seq2 rfl (cf_seq2 (HeaderRoom.flags ..).2 (cf_seq2 rfl
      (cf_seq2 hc (cf_seq2 (by rfl) (cf_keepP _))))))⟩

end Foundations.PKE.HeaderGate
