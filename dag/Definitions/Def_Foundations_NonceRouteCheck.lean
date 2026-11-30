import Definitions.Def_Foundations_NonceRouteGrammar

namespace Foundations.NonceRouteCheck
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM NonceRouteGrammar
abbrev W := List Bool

/-- Read through the last field; only this last payload remains on tape 1. -/
def last (B : ℕ) : ℕ → Prog 6
  | 0 => .prim (.clear 1) ⨾ rdN 1 3 5 B
  | k+1 => .prim (.clear 1) ⨾ rdN 1 3 5 B ⨾ last B k

theorem last_run (B : ℕ) (xs : List W) (iv : W) (s : Store 6)
    (h : s 3 = encodeTuple (xs++[iv])) (h5 : s 5=[]) (hl : ∀ w ∈ xs++[iv], w.length < B) :
    (last B xs.length).run s 1=iv ∧ (last B xs.length).run s 2=s 2 ∧ (last B xs.length).run s 5=[] := by
  induction xs generalizing s with
  | nil =>
    simp only [List.nil_append,encodeTuple_cons,encodeTuple_nil] at h
    simp only [List.length_nil,last,run_seq,run_prim]
    rw [run_rdN (by decide) (by decide) (by decide) iv [] B _
      (by simpa [Prim.apply] using h) (by simpa [Prim.apply] using h5) (hl iv (by simp))]
    simp [Prim.apply,h5]
  | cons x xs ih =>
    simp only [List.cons_append,encodeTuple_cons] at h
    simp only [List.length_cons,last,run_seq,run_prim]
    rw [run_rdN (by decide) (by decide) (by decide) x (encodeTuple (xs++[iv])) B _
      (by simpa [Prim.apply] using h) (by simpa [Prim.apply] using h5) (hl x (by simp))]
    let v := Function.update (Function.update ((Prim.clear 1).apply s) 1 (((Prim.clear 1).apply s) 1 ++ x)) 3 (encodeTuple (xs++[iv]))
    have z := ih v (by simp [v]) (by simp [v,Prim.apply,h5]) (by intro w hw; exact hl w (by simp [hw]))
    simpa only [v,Prim.apply,Function.update_of_ne (by decide : (2 : Fin 6) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 6) ≠ 1)] using z

def flip : Prog 6 := .ifBit 4 (.prim (.clear 4)) (putW 4 [true])
def fresh (B k ivLen T : ℕ) : Prog 6 :=
  .prim (.copy 3 0) ⨾ last B k ⨾ PKE.HybridRelay.scan (ivLen+1) T ⨾ flip

theorem fresh_run (B ivLen T : ℕ) (xs : List W) (iv : W) (used : List W) (s : Store 6)
    (hq : s 0=encodeTuple (xs++[iv])) (hl : ∀ w ∈ xs++[iv], w.length<B)
    (h2 : s 2=encodeTuple used) (h5 : s 5=[]) (ht : used.length≤T) (hn : ∀ w ∈ used,w.length=ivLen) :
    (fresh B xs.length ivLen T).run s 4 = if iv ∈ used then [] else [true] := by
  let v := (Prim.copy 3 0).apply s
  let z := (last B xs.length).run v
  obtain ⟨hi,hlog,hz⟩ := last_run B xs iv v (by simp [v,Prim.apply,hq]) (by simp [v,Prim.apply,h5]) hl
  have hg := PKE.HybridRelay.scan_result (ivLen+1) T used z ht (by intro w hw; rw [hn w hw]; omega)
    (hlog.trans (by simp [v,Prim.apply,h2])) hz
  change (PKE.HybridRelay.scan (ivLen+1) T).run z 4 = _ at hg
  change flip.run ((PKE.HybridRelay.scan (ivLen+1) T).run z) 4 = _
  change z 1=iv at hi
  rw [hi] at hg
  by_cases e : iv ∈ used <;> simp [flip,run_ifBit,hd,hg,e,run_putW,run_prim,Prim.apply]

def k (privacy : Bool) := if privacy then 3 else 2
def check (p : AEAD.Params) (privacy : Bool) (B T : ℕ) : Prog 6 :=
  NonceRouteGrammar.scan (shapes p privacy) ⨾ .ifBit 4 (fresh B (k privacy) p.nonceLen T) (Prog.nop 4)

def allowed (p : AEAD.Params) (privacy : Bool) (q : W) (used : List W) : Prop :=
  ∃ m ∈ p.msgLens, ∃ d ∈ p.adLens, ∃ xs : List W, ∃ iv : W,
    (xs++[iv]).map List.length = lengths privacy m d p.nonceLen ∧ q=encodeTuple (xs++[iv]) ∧ iv ∉ used

private theorem split_fields (privacy : Bool) (m d n : ℕ) (xs : List W)
    (h : xs.map List.length = lengths privacy m d n) :
    ∃ ys : List W, ∃ iv : W, xs=ys++[iv] ∧ ys.length=k privacy := by
  have sz : xs.length = k privacy+1 := by
    have hh := congrArg List.length h
    cases privacy <;> simpa [k,lengths] using hh
  cases xs using List.reverseRecOn with
  | nil => simp at sz
  | append_singleton ys iv => exact ⟨ys,iv,rfl,by simpa using sz⟩

private theorem field_le (xs : List W) (w : W) (h : w ∈ xs) : w.length ≤ (encodeTuple xs).length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|ht <;> simp only [encodeTuple_cons,List.length_append,length_frame]
    · omega
    · have := ih ht; omega

open Classical in
theorem law (p : AEAD.Params) (privacy : Bool) (B T : ℕ) (q : W) (used : List W) (s : Store 6)
    (hq : s 0=q) (h2 : s 2=encodeTuple used) (h5 : s 5=[])
    (hlen : q.length < B) (ht : used.length≤T) (hn : ∀ w ∈ used,w.length=p.nonceLen) :
    (check p privacy B T).run s 4 = if allowed p privacy q used then [true] else [] := by
  let u := (NonceRouteGrammar.scan (shapes p privacy)).run s
  have keep (i : Fin 6) (h3 : i≠3) (h4 : i≠4) : u i=s i :=
    run_eq_of_preserves _ (scan_cf _) (scan_pres _ i h3 h4) s
  have eq : u 4=if valid p privacy q then [true] else [] := by
    simpa [u,valid,hq] using scan_run (shapes p privacy) s
  change (if hd (u 4) then (fresh B (k privacy) p.nonceLen T).run u else (Prog.nop 4).run u) 4 = _
  by_cases ok : valid p privacy q = true
  · obtain ⟨m,hm,d,hd',ws,hw,hq'⟩ := (admitted p privacy q).mp ok
    obtain ⟨xs,iv,rfl,hk⟩ := split_fields privacy m d _ ws hw
    have ha : allowed p privacy q used ↔ iv ∉ used := by
      constructor
      · rintro ⟨_,_,_,_,xs',iv',_,h',hf⟩
        have e := encodeTuple_injective (hq'.symm.trans h')
        have : iv=iv' := by simpa using congrArg List.getLast? e
        exact this.symm ▸ hf
      · exact fun hf => ⟨m,hm,d,hd',xs,iv,hw,hq',hf⟩
    simp only [eq,ok,ite_true,hd,List.headD_cons]
    rw [← hk,fresh_run _ _ _ xs iv used _ ((keep 0 (by decide) (by decide)).trans (hq.trans hq'))
      (by intro w hh; exact (field_le _ w hh).trans_lt (hq' ▸ hlen))
      ((keep 2 (by decide) (by decide)).trans h2) ((keep 5 (by decide) (by decide)).trans h5) ht hn]
    by_cases hi : iv∈used <;> simp [ha,hi]
  · have na : ¬allowed p privacy q used := by
      rintro ⟨m,hm,d,hd',xs,iv,hh,he,_⟩
      exact ok ((admitted ..).mpr ⟨m,hm,d,hd',xs++[iv],hh,he⟩)
    simp [eq,ok,na,hd,run_nop]

end Foundations.NonceRouteCheck
