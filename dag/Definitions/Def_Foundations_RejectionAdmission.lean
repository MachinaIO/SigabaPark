import Definitions.Def_Foundations_RejectionSelected
import Definitions.Def_Foundations_Impl_EtM

/-! A six-tape admission check for the CPA wrapper of Boneh–Shoup Theorem 9.1.
The grammar accepts exactly two canonical bit-string frames with equal payload
length in the public length set. The history check counts complete frames,
including an empty ciphertext's one-bit frame. -/

namespace Foundations.RejectionAdmission
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM

abbrev Pattern := List (Option Bool)
def cells : ℕ → Pattern
  | 0 => []
  | n+1 => some true :: none :: cells n

def pairPattern (n : ℕ) : Pattern :=
  cells n ++ [some false] ++ cells n ++ [some false]

def acceptsPattern : Pattern → List Bool → Bool
  | [], w => w.isEmpty
  | _ :: _, [] => false
  | t :: ts, b :: bs => (t.isNone || t == some b) && acceptsPattern ts bs

theorem cells_spec (n : ℕ) (rest : Pattern) (w : List Bool) :
    acceptsPattern (cells n ++ rest) w = true ↔
      ∃ m tail, m.length = n ∧ w = NumberKit.frameBody m ++ tail ∧ acceptsPattern rest tail = true := by
  induction n generalizing w with
  | zero =>
    simp [cells, List.length_eq_zero_iff, NumberKit.frameBody]
  | succ n ih =>
    have cut : (∃ m tail : List Bool, m.length = n+1 ∧ w = NumberKit.frameBody m ++ tail ∧
        acceptsPattern rest tail = true) ↔
        ∃ (b : Bool) (u : List Bool), w = true :: b :: u ∧ acceptsPattern (cells n ++ rest) u = true := by
      constructor
      · rintro ⟨m,tail,hm,hw,ht⟩
        cases m with
        | nil => simp at hm
        | cons b m =>
          exact ⟨b,NumberKit.frameBody m ++ tail,by simpa [NumberKit.frameBody] using hw,
            (ih _).2 ⟨m,tail,by simpa using hm,rfl,ht⟩⟩
      · rintro ⟨b,u,hw,hu⟩
        obtain ⟨m,tail,hm,he,ht⟩ := (ih u).1 hu
        exact ⟨b::m,tail,by simp [hm],by simp [hw,he,NumberKit.frameBody],ht⟩
    rw [cut]
    cases w with
    | nil => simp [cells,acceptsPattern]
    | cons b w => cases w with
      | nil => simp [cells,acceptsPattern]
      | cons c w => cases b <;> simp [cells,acceptsPattern]

private theorem end_spec (rest : Pattern) (w : List Bool) :
    acceptsPattern (some false :: rest) w = true ↔ ∃ t, w = false :: t ∧ acceptsPattern rest t = true := by
  cases w with
  | nil => simp [acceptsPattern]
  | cons b bs => cases b <;> simp [acceptsPattern]

theorem pair_spec (n : ℕ) (w : List Bool) :
    acceptsPattern (pairPattern n) w = true ↔ ∃ l r : List Bool,
      l.length = n ∧ r.length = n ∧ w = encodeTuple [l,r] := by
  simp only [pairPattern,List.append_assoc,List.cons_append,List.nil_append,cells_spec,end_spec]
  constructor
  · rintro ⟨l,_,hl,rfl,t,rfl,r,_,hr,rfl,x,rfl,hx⟩
    have hz : x = [] := by simpa [acceptsPattern] using hx
    subst x
    exact ⟨l,r,hl,hr,by simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,NumberKit.frame_eq,
      List.append_assoc]⟩
  · rintro ⟨l,r,hl,hr,rfl⟩
    refine ⟨l,_,hl,?_,_,rfl,r,_,hr,rfl,[],rfl,rfl⟩
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,NumberKit.frame_eq,List.append_assoc]

noncomputable def valid (p : Cipher.Params) (w : List Bool) : Bool :=
  (p.msgLens.sort (· ≤ ·)).any fun n => acceptsPattern (pairPattern n) w

theorem valid_eq (p : Cipher.Params) (w : List Bool) :
    valid p w = (CPACipher.lorPair p false w).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [valid,List.any_eq_true,Finset.mem_sort,pair_spec]
  constructor
  · rintro ⟨n,hn,l,r,hl,hr,rfl⟩
    rw [CPACipher.lorPair_encodeTuple p false l r (show l.length ∈ p.msgLens from hl ▸ hn)
      (show r.length ∈ p.msgLens from hr ▸ hn) (hl.trans hr.symm)]
    rfl
  · unfold CPACipher.lorPair
    split
    · rename_i l r h
      split
      · rename_i hv
        intro _
        exact ⟨l.length,hv.1,l,r,rfl,hv.2.2.symm,(EtM.decodeArgs_some h).2.symm⟩
      · simp
    · simp

/-- Register 3 contains the unread input. A successful match sets register 4. -/
def test : Pattern → Prog 6
  | [] => .ifBlank 3 (.prim (.clear 4) ⨾ .prim (.cons 4 true)) (.prim (.clear 4))
  | none :: ts => .ifBlank 3 (.prim (.clear 4)) (.prim (.tail 3) ⨾ test ts)
  | some true :: ts => .ifBit 3 (.prim (.tail 3) ⨾ test ts) (.prim (.clear 4))
  | some false :: ts => .ifBlank 3 (.prim (.clear 4))
      (.ifBit 3 (.prim (.clear 4)) (.prim (.tail 3) ⨾ test ts))

theorem test_result (ts : Pattern) (s : Store 6) :
    (test ts).run s 4 = if acceptsPattern ts (s 3) then [true] else [] := by
  induction ts generalizing s with
  | nil => by_cases hz : s 3 = [] <;> simp [test,acceptsPattern,run_ifBlank,hz,run_seq,run_prim,Prim.apply]
  | cons t ts ih =>
    cases t with
    | none => cases h : s 3 <;> simp [test,acceptsPattern,run_ifBlank,run_seq,run_prim,Prim.apply,h,ih]
    | some x =>
      cases h : s 3 with
      | nil => cases x <;> simp [test,acceptsPattern,run_ifBlank,run_ifBit,hd,h,run_prim,Prim.apply]
      | cons b w =>
        cases x <;> cases b <;> simp [test,acceptsPattern,run_ifBlank,run_ifBit,hd,h,run_seq,run_prim,Prim.apply,ih]

theorem test_lf (ts : Pattern) : (test ts).LoopFree := by
  induction ts with
  | nil => simp [test,LoopFree]
  | cons t ts ih => rcases t with _ | (_|_) <;> simp [test,LoopFree,ih]

theorem test_cf (ts : Pattern) : (test ts).CoinFree := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rcases t with _ | (_|_) <;> simpa [test,CoinFree,coinFreeB] using ih

theorem test_pres (ts : Pattern) (i : Fin 6) (h3 : i ≠ 3) (h4 : i ≠ 4) :
    (test ts).Preserves i := by
  induction ts with
  | nil => simp [test,Preserves,Prim.writes,h4]
  | cons t ts ih => rcases t with _ | (_|_) <;> simp [test,Preserves,Prim.writes,h3,h4,ih]

def search : List ℕ → Prog 6
  | [] => .prim (.clear 4)
  | n :: ns => .prim (.copy 3 0) ⨾ test (pairPattern n) ⨾ .ifBit 4 (Prog.nop 4) (search ns)

theorem search_result (ns : List ℕ) (s : Store 6) :
    (search ns).run s 4 = if ns.any (fun n => acceptsPattern (pairPattern n) (s 0)) then [true] else [] := by
  induction ns generalizing s with
  | nil => simp [search,run_prim,Prim.apply]
  | cons n ns ih =>
    let v := (Prim.copy 3 0).apply s
    let z := (test (pairPattern n)).run v
    have h0 : z 0 = s 0 := (run_eq_of_preserves _ (test_cf _) (test_pres _ _ (by decide) (by decide)) v).trans
      (by simp [v,Prim.apply])
    have h4 : z 4 = if acceptsPattern (pairPattern n) (s 0) then [true] else [] := by
      simpa [z,v,Prim.apply] using test_result (pairPattern n) v
    change (if hd (z 4) then (Prog.nop 4).run z else (search ns).run z) 4 = _
    cases hh : acceptsPattern (pairPattern n) (s 0) <;> simp [h4,hh,hd,run_nop,ih,h0]

theorem search_lf (ns : List ℕ) : (search ns).LoopFree := by
  induction ns with
  | nil => trivial
  | cons n ns ih => exact ⟨trivial,test_lf _, trivial,ih⟩

theorem search_cf (ns : List ℕ) : (search ns).CoinFree := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simpa [search,CoinFree,coinFreeB,Prog.nop] using And.intro (test_cf (pairPattern n)) ih

theorem search_pres (ns : List ℕ) (i : Fin 6) (h3 : i ≠ 3) (h4 : i ≠ 4) :
    (search ns).Preserves i := by
  induction ns with
  | nil => simp [search,Preserves,Prim.writes,h4]
  | cons n ns ih => simp [search,Preserves,Prim.writes,h3,h4,test_pres _ _ h3 h4,Prog.nop,ih]

/-- Inspect up to n complete ciphertext frames, accepting if the log ends
strictly before the nth frame. The tag accumulator is cleared between frames. -/
def room (W : ℕ) : ℕ → Prog 6
  | 0 => .prim (.clear 4)
  | n+1 => .ifBlank 3 (.prim (.clear 4) ⨾ .prim (.cons 4 true))
      (.prim (.clear 1) ⨾ rdN 1 3 5 W ⨾ room W n)

theorem room_lf (W n : ℕ) : (room W n).LoopFree := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨⟨trivial,trivial⟩,trivial,lf_rdN ..,ih⟩

theorem room_cf (W n : ℕ) : (room W n).CoinFree := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [room,CoinFree,coinFreeB] using And.intro (cf_rdN (1 : Fin 6) 3 5 W) ih

theorem room_pres (W n : ℕ) (i : Fin 6) (hi : i = 0 ∨ i = 2) : (room W n).Preserves i := by
  induction n with
  | zero => rcases hi with rfl|rfl <;> simp [room,Preserves,Prim.writes]
  | succ n ih =>
    have h : (rdN 1 3 5 W : Prog 6).Preserves i := by
      apply HashSignS.pres_rdN <;> rcases hi with rfl|rfl <;> decide
    rcases hi with rfl|rfl <;> simpa [room,Preserves,Prim.writes] using And.intro h ih

theorem room_result (W n : ℕ) (cs : List (List Bool)) (s : Store 6) (h3 : s 3 = encodeTuple cs)
    (h5 : s 5 = []) (hw : ∀ c ∈ cs, c.length < W) :
    (room W n).run s 4 = if cs.length < n then [true] else [] := by
  induction n generalizing cs s with
  | zero => simp [room,run_prim,Prim.apply]
  | succ n ih =>
    cases cs with
    | nil => simp [room,run_ifBlank,h3,encodeTuple,run_seq,run_prim,Prim.apply]
    | cons c cs =>
      rw [Prog.encodeTuple_cons] at h3
      have hn : s 3 ≠ [] := by rw [h3]; simp [MultiTapeTM.frame]
      rw [room,run_ifBlank,if_neg hn,run_seq,run_prim,run_seq,
        run_rdN (by decide) (by decide) (by decide) c (encodeTuple cs) W _
          (by simpa [Prim.apply] using h3) (by simpa [Prim.apply] using h5) (hw _ (by simp)),
        ih cs _ (by simp) (by simpa [Prim.apply] using h5)
          (fun x hx => hw x (List.mem_cons_of_mem _ hx))]
      simp

def slots (one : Bool) (T : ℕ) := if one then min T 1 else T

noncomputable def allow (one : Bool) (T : ℕ) (p : Cipher.Params) (cs : List (List Bool)) (q : List Bool) : Bool :=
  decide (cs.length < slots one T) && valid p q

noncomputable def check (one : Bool) (T W : ℕ) (p : Cipher.Params) : Prog 6 :=
  .prim (.copy 3 2) ⨾ room W (slots one T) ⨾
    .ifBit 4 (search (p.msgLens.sort (· ≤ ·))) (Prog.nop 4) ⨾
    .prim (.clear 1) ⨾ .prim (.clear 3) ⨾ .prim (.clear 5)

def checked (q log : List Bool) (ok : Bool) : Store 6 :=
  Function.update (Inline.layout (m := 3) q [] log) 4 (if ok then [true] else [])

theorem check_run (one : Bool) (T W : ℕ) (p : Cipher.Params) (cs : List (List Bool)) (q : List Bool)
    (hw : ∀ c ∈ cs, c.length < W) :
    (check one T W p).run (Inline.layout (m := 3) q [] (encodeTuple cs)) =
      checked q (encodeTuple cs) (allow one T p cs q) := by
  let v := (Prim.copy 3 2).apply (Inline.layout (m := 3) q [] (encodeTuple cs))
  let z := (room W (slots one T)).run v
  let ns := p.msgLens.sort (· ≤ ·)
  let y := if hd (z 4) then (search ns).run z else z
  have z0 : z 0 = q := (run_eq_of_preserves _ (room_cf ..) (room_pres _ _ _ (by simp)) v).trans
    (by simp [v,Prim.apply,Inline.layout])
  have z2 : z 2 = encodeTuple cs := (run_eq_of_preserves _ (room_cf ..) (room_pres _ _ _ (by simp)) v).trans
    (by simp [v,Prim.apply,Inline.layout])
  have z4 : z 4 = if cs.length < slots one T then [true] else [] := room_result W _ cs v
    (by simp [v,Prim.apply,Inline.layout]) (by simp [v,Prim.apply,Inline.layout]) hw
  have keep (i : Fin 6) (hi : i = 0 ∨ i = 2) : y i = z i := by
    unfold y; split
    · apply run_eq_of_preserves _ (search_cf _) (search_pres ..)
      all_goals rcases hi with rfl|rfl <;> decide
    · rfl
  have y4 : y 4 = if allow one T p cs q then [true] else [] := by
    by_cases h : cs.length < slots one T <;>
      simp [y,z4,h,allow,hd,search_result,z0,ns,valid]
  change (.prim (.clear 1) ⨾ .prim (.clear 3) ⨾ .prim (.clear 5) : Prog 6).run
    (if hd (z 4) then (search ns).run z else (Prog.nop 4).run z) = _
  rw [run_nop]
  change (.prim (.clear 1) ⨾ .prim (.clear 3) ⨾ .prim (.clear 5) : Prog 6).run y = _
  funext i; fin_cases i <;> simp [run_seq,run_prim,Prim.apply,checked,Inline.layout,
    keep 0 (by simp),keep 2 (by simp),y4,z0,z2]

theorem check_lf (one : Bool) (T W : ℕ) (p : Cipher.Params) : (check one T W p).LoopFree :=
  ⟨trivial,room_lf ..,⟨search_lf _,trivial⟩,trivial,trivial,trivial⟩

theorem check_cf (one : Bool) (T W : ℕ) (p : Cipher.Params) : (check one T W p).CoinFree := by
  simpa [check,CoinFree,coinFreeB,Prog.nop] using
    And.intro (room_cf W (slots one T)) (search_cf (p.msgLens.sort (· ≤ ·)))

end Foundations.RejectionAdmission
