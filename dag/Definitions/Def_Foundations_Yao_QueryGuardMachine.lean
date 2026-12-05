import Definitions.Def_Foundations_Yao_QueryGuard

/-! The validator's terminal test checks that it consumed the whole query.
Both the law and the clock include malformed query words. -/
namespace Foundations.Yao.QueryGuardMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling QueryGrammar QueryGuard GGMHM

def finalP : Prog 42 := .prim (.clear 41) ⨾ .ifBlank 1
  (.ifBlank 0 (.prim (.snoc 41 true)) (.prim (.snoc 41 false))) (.prim (.snoc 41 false))
def program (p : Params) := QueryGuard.core p ⨾ finalP
noncomputable def machine (p : Params) (T : ℕ) := pM (program p) T

def Certified (P : Prog 42) (c : ℕ) := P.LoopFree ∧ P.CoinFree ∧ P.pcount = c

theorem seq' {P Q : Prog 42} {c d : ℕ} (hp : Certified P c) (hq : Certified Q d) :
    Certified (P ⨾ Q) (c+d) := by
  obtain ⟨hl,hc,hn⟩ := hp; obtain ⟨hl',hc',hn'⟩ := hq
  exact ⟨⟨hl,hl'⟩,SchnorrM.SchnorrImpl.cf_seq hc hc',by simp [pcount,hn,hn']⟩

theorem iter' {P : Prog 42} {c : ℕ} (hp : Certified P c) (n : ℕ) :
    Certified (iter 0 P n) (n*c+1) :=
  ⟨loopFree_iter _ _ hp.1 _,coinFree_iter _ _ hp.2.1 _,by simp [pcount_iter,hp.2.2]⟩

theorem bit' (b : Bool) : Certified (bit b) 5 := by cases b <;> exact ⟨by repeat constructor,rfl,rfl⟩
theorem any' : Certified any 3 := ⟨by repeat constructor,rfl,rfl⟩
theorem ones' (n : ℕ) : Certified (ones n) (n*5+1) := iter' (bit' true) _

theorem count' (d m : ℕ) : Certified (QueryGrammar.count d m) (m*((d+1)*5+7)+5) := by
  induction m with
  | zero => simpa [QueryGrammar.count] using bit' false
  | succ m ih =>
    obtain ⟨hl,hc,hn⟩ := seq' (ones' (d+1)) ih
    have hb := bit' false
    refine ⟨⟨hl,hb.1⟩,?_,?_⟩
    · change (coinFreeB _ && coinFreeB _) = true
      exact Bool.and_eq_true_iff.mpr ⟨hc,hb.2.1⟩
    · change pcount (ones (d+1) ⨾ QueryGrammar.count d m) + (bit false).pcount + 1 = _
      rw [hn,hb.2.2];ring

def iCount (d cap : ℕ) := ((2^d-1)*5+1)+(cap*(((2^(d+1)-1)+1)*5+7)+5)

theorem idx' (d cap : ℕ) : Certified (idx d cap) (iCount d cap) :=
  seq' (ones' _) (count' _ _)

theorem fixed' (w : Word) : Certified (fixed w) (w.length*5+1) := by
  induction w with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons b w ih => simpa [fixed,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using seq' (bit' b) ih

def work (p : Params) :=
  let cap := nW p-1
  let g := p.gates*(iCount 3 cap+iCount 2 cap)+1
  let o := p.outputs*iCount 2 cap+1
  let x := p.inputs*(5+3)+1+(1*5+1)
  (g+((2*5+1)+(o+((2*5+1)+(1*5+1)))))+(x+x)+6

theorem certified (p : Params) : Certified (program p) (work p) := by
  have hg := iter' (seq' (idx' 3 (nW p-1)) (idx' 2 (nW p-1))) p.gates
  have ho := iter' (idx' 2 (nW p-1)) p.outputs
  have hm := fixed' (QueryBytes.mark 1)
  have hz := fixed' (QueryBytes.mark 0)
  have hx := seq' (iter' (seq' (bit' true) any') p.inputs) hz
  have hf : Certified finalP 6 := ⟨by repeat constructor,rfl,rfl⟩
  exact seq' (seq' (seq' hg (seq' hm (seq' ho (seq' hm hz)))) (seq' hx hx)) hf

def valid (p : Params) (q : Word) := ∃ f x y, IsCircuit p f ∧ IsInput p x ∧ IsInput p y ∧
  q = encodeTuple [encCircuit f,x,y]

theorem parse_iff (p : Params) (b : Bool) (q : Word) :
    (OneShotParse.parse p b q).isSome = true ↔ valid p q := by
  constructor
  · intro h
    unfold OneShotParse.parse at h
    cases ha : OneShotParse.args 3 q with
    | none => simp [ha] at h
    | some ws =>
      rcases ws with _ | ⟨wf,_ | ⟨x,_ | ⟨y,_ | ws⟩⟩⟩ <;> simp [ha] at h
      cases hf : OneShotParse.circuit wf with
      | none => simp [hf] at h
      | some f =>
        have hv : OneShotParse.shape p f = true ∧ x.length = p.inputs ∧ y.length = p.inputs := by
          simpa [hf,Bool.and_eq_true,and_assoc] using h
        have hw : encCircuit f = wf := by
          rw [OneShotParse.circuit_eq] at hf
          unfold decodeBy at hf
          split at hf
          next hh => exact Option.some.inj hf ▸ Classical.choose_spec hh
          next => contradiction
        have he : encodeTuple [wf,x,y] = q := by
          dsimp only [OneShotParse.args] at ha
          split at ha
          next hh => exact Option.some.inj ha ▸ hh.2
          next => contradiction
        exact ⟨f,x,y,(OneShotParse.shape_iff ..).mp hv.1,hv.2.1,hv.2.2,by rw [hw]; exact he.symm⟩
  · rintro ⟨f,x,y,hf,hx,hy,rfl⟩
    have hc := (OneShotParse.shape_iff ..).mpr hf
    simp [OneShotParse.parse,OneShotParse.args_eq,decodeArgs_encodeTuple' (n := 3) [_,_,_] rfl,
      OneShotParse.circuit_enc,hc,IsInput] at hx hy ⊢
    simp [hx,hy]

theorem run_program (p : Params) (b : Bool) (s : Store 42) (h1 : s 1 = []) :
    run (program p) s 41 = [(OneShotParse.parse p b (s 0)).isSome] := by
  let t := run (QueryGuard.core p) s
  have hh : (t 1 = [] ∧ t 0 = []) ↔ valid p (s 0) := by
    rw [show (t 1 = [] ∧ t 0 = []) ↔ _ from core_ok p s []]
    simp [valid,h1]
  have he := (parse_iff p b (s 0)).trans hh.symm
  change run finalP t 41 = _
  cases hp : (OneShotParse.parse p b (s 0)).isSome <;>
    by_cases h : t 1 = [] <;> by_cases h' : t 0 = [] <;>
      simp_all [finalP,run_seq,run_prim,run_ifBlank,Prim.apply]

theorem run_machine (p : Params) (b : Bool) (T : ℕ) (q : Word) (hq : q.length ≤ T) :
    (machine p T).run q = PMF.pure [(OneShotParse.parse p b q).isSome] := by
  rw [machine,run_pM _ (certified p).1 (certified p).2.1 _ _ hq,run_program p b _ (by simp [inputStore])]
  simp [inputStore]

theorem cost_machine (p : Params) (T : ℕ) : (machine p T).cost ≤ KM*(T+work p+1)^2 := by
  simpa only [machine,← (certified p).2.2] using cost_pM_le _ (certified p).1 T

end Foundations.Yao.QueryGuardMachine
