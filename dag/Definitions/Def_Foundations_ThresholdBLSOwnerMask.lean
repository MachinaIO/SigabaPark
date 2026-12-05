import Definitions.Def_Foundations_ThresholdBLSShapePacket

/-! Expand a runtime owner bitmap using the source-selected public row schedule.
False row bits replace the entire row by zero before solving. -/
namespace Foundations.ThresholdBLSOwnerMask
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM
open ThresholdBLSRuntimeGroups (Word schedule)
def step : Prog 42 := .ifBlank 1 (nop 41) (.prim (.pop 1 3) ⨾ .ifBit 3
  (.ifBit 2 (.prim (.snoc 41 false)) (.prim (.snoc 41 true))) (.prim (.pop 2 4)))
def scan : ℕ → Prog 42
  | 0 => nop 41
  | n+1 => step ⨾ scan n
def cap (owners rows : ℕ) := 2*(owners+rows)+2*owners+2
noncomputable def machine (owners rows : ℕ) := parseM [1,2] (scan (owners+rows))
  (cap owners rows+1) (cap owners rows)
def emit : Word → Word → Word
  | [],_ => []
  | true::cs,bs => (!(hd bs))::emit cs bs
  | false::cs,bs => emit cs bs.tail

theorem exec (n : ℕ) (cs bs : Word) (s : Store 42) (hc : s 1=cs) (hb : s 2=bs) (hn : cs.length≤n) :
    run (scan n) s 41=s 41++emit cs bs := by
  induction n generalizing cs bs s with
  | zero =>
    obtain rfl : cs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [scan,emit]
  | succ n ih =>
    cases cs with
    | nil => simp [scan,step,hc,run_seq,run_ifBlank,ih [] bs s hc hb (by simp),emit]
    | cons c cs =>
      let t := run step s
      have len : cs.length≤n := by simpa using hn
      cases c
      · have h : t 1=cs ∧ t 2=bs.tail ∧ t 41=s 41 := by
          simp [t,step,run_ifBlank,run_seq,run_prim,run_ifBit,Prim.apply,hc,hb,hd,Function.update_apply]
        rw [scan,run_seq,ih cs bs.tail t h.1 h.2.1 len,h.2.2,emit]
      · have h : t 1=cs ∧ t 2=bs ∧ t 41=s 41++[!(hd bs)] := by
          cases e : hd bs <;> simp [t,step,run_ifBlank,run_seq,run_prim,run_ifBit,Prim.apply,hc,hb,e,Function.update_apply,show hd (true::cs)=true from rfl]
        rw [scan,run_seq,ih cs bs t h.1 h.2.1 len,h.2.2,emit,List.append_assoc]
        rfl

theorem emit_run (m : ℕ) (tail : Word) (b : Bool) (bs : Word) :
    emit (List.replicate m true++false::tail) (b::bs)=List.replicate m (!b)++emit tail bs := by
  induction m with
  | zero => simp [emit]
  | succ m ih => simp [List.replicate_succ,emit,hd,ih]

theorem expanded (data : List (ℕ × Bool)) : emit (schedule (data.map Prod.fst)) (data.map Prod.snd)=
    data.flatMap (fun p => List.replicate p.1 (!p.2)) := by
  induction data with
  | nil => rfl
  | cons a data ih =>
    change emit ((List.replicate a.1 true++[false])++schedule (data.map Prod.fst)) (a.2::data.map Prod.snd)=_
    rw [List.append_assoc]
    simpa only [List.cons_append,List.nil_append,emit_run,ih,List.flatMap_cons]

theorem flags (n : ℕ) : (scan n).LoopFree ∧ (scan n).CoinFree ∧ (scan n).pcount≤1+10*n := by
  induction n with
  | zero => exact ⟨trivial,rfl,le_rfl⟩
  | succ n ih =>
    refine ⟨⟨⟨trivial,trivial,⟨trivial,trivial⟩,trivial⟩,ih.1⟩,?_,?_⟩
    · simpa [scan,step,nop,CoinFree,coinFreeB] using ih.2.1
    · simp [scan,step,pcount,nop,Nat.mul_succ];omega

theorem runMask (owners rows : ℕ) (data : List (ℕ × Bool)) (hn : data.length≤owners) (hr : (data.map Prod.fst).sum≤rows) :
    (machine owners rows).run (encodeTuple [schedule (data.map Prod.fst),data.map Prod.snd])=
      PMF.pure (data.flatMap (fun p => List.replicate p.1 (!p.2))) := by
  have hc : (schedule (data.map Prod.fst)).length≤owners+rows := by rw [ThresholdBLSShapePacket.scheduleLength,List.length_map];omega
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags _).1 (flags _).2.1 _ _
    [schedule (data.map Prod.fst),data.map Prod.snd] rfl
    (by intro x hx;simp only [List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl <;> (try simp only [List.length_map]) <;> unfold cap <;> omega)
    (by simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_map];unfold cap;omega)]
  rw [←expanded]
  exact congrArg PMF.pure (exec (owners+rows) (schedule (data.map Prod.fst)) (data.map Prod.snd) _ rfl rfl hc)

theorem cost (owners rows : ℕ) : (machine owners rows).cost ≤ GGMHM.KM*(cap owners rows+
    2*(8*(cap owners rows+1)+2)+(1+10*(owners+rows))+2)^2 := by
  apply (cost_parseM_le [1,2] (flags (owners+rows)).1 (cap owners rows+1) (cap owners rows)).trans
  have h := (flags (owners+rows)).2.2
  gcongr <;> first | exact h | decide
end Foundations.ThresholdBLSOwnerMask
