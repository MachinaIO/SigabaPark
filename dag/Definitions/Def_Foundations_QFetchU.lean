import Definitions.Def_Foundations_QFetch

/-!
# Running an adversary on a fetched input with polynomial overhead

The added channel's answer tape serves as the adversary's read-only input.
The finite control stores the virtual input head position and follows the
clamped endmarker convention. The fetched word stays on the answer tape.
Each simulated transition takes one machine step.
-/

namespace Foundations.QFetchU

open SigabaNeo SigabaNeo.Inline Cslib Turing MultiTapeMachine Foundations.QFetch

abbrev States (S : Type) (l N : ℕ) := Fin (l+1) ⊕ (S × Fin (N+2))

def shift (i : ℕ) (sym : Option Bool) : SignType → SignType
  | .neg => if i = 0 then 0 else -1
  | .zero => 0
  | .pos => if i ≠ 0 ∧ sym = none then 0 else 1

def pos {N : ℕ} (w : List Bool) (h : w.length ≤ N) (i : Fin (w.length+2)) : Fin (N+2) :=
  ⟨i.val,by have := i.isLt;omega⟩

def headCh (w : List Bool) (i : Fin (w.length+2)) : Channel Bool :=
  ⟨[],w,(i.val : ℤ)-1⟩

theorem sym_head (w : List Bool) (i : Fin (w.length+2)) :
    (headCh w i).answerSymbol = inSym w i := by
  rcases i with ⟨_ | j,h⟩
  · simp [headCh,Channel.answerSymbol,inSym]
  · simp [headCh,Channel.answerSymbol,inSym]

theorem none_end (w : List Bool) (i : Fin (w.length+2)) (hi : i.val ≠ 0) :
    inSym w i = none ↔ i.val = w.length+1 := by
  simp [inSym,hi,List.getElem?_eq_none_iff]
  have := i.isLt
  omega

theorem move_spec {N : ℕ} (w : List Bool) (h : w.length ≤ N) (i : Fin (w.length+2)) (d : SignType) :
    let e := shift i.val (inSym w i) d
    moveInputPos (pos w h i) e = pos w h (moveInputPos i d) ∧
    (i.val : ℤ)-1+(e : ℤ) = ((moveInputPos i d).val : ℤ)-1 := by
  have hi := i.isLt
  have he : i.val ≠ 0 ∧ inSym w i = none ↔ i.val = w.length+1 := by
    constructor
    · rintro ⟨hn,hs⟩; exact (none_end w i hn).1 hs
    · intro hh; have hn : i.val ≠ 0 := by omega
      exact ⟨hn,(none_end w i hn).2 hh⟩
  have val {L : ℕ} (p : Fin (L+2)) (d : SignType) :
      ((moveInputPos p d).val : ℤ) = min ((L : ℤ)+1) (max 0 ((p.val : ℤ)+(d : ℤ))) := by
    unfold moveInputPos
    dsimp only
    split <;> simp only [Int.ofNat_toNat,Nat.cast_add,Nat.cast_one] <;> omega
  have ext {L : ℕ} {p q : Fin (L+2)} (hv : (p.val : ℤ) = (q.val : ℤ)) : p = q := by
    apply Fin.ext; omega
  constructor
  · apply ext
    change ((moveInputPos _ _).val : ℤ) = ((moveInputPos i d).val : ℤ)
    rw [val,val]
    change min _ (max 0 ((i.val : ℤ)+_)) = _
    cases d <;> simp only [shift,he] <;> (try split_ifs) <;>
      norm_num <;> omega
  · rw [val]
    cases d <;> simp only [shift,he] <;> (try split_ifs) <;>
      norm_num <;> omega

variable {k ops : ℕ} {S : Type} (w : List Bool) (N : ℕ)

def writeSt (S : Type) (j : ℕ) : States S w.length N := .inl ⟨min j w.length,by omega⟩
def simSt {l : ℕ} (q : S) (i : Fin (N+2)) : States S l N := .inr (q,i)

def tr (M : MultiTapePTM k Bool S (Fin ops)) :
    States S w.length N → Option Bool → (Fin k → Option Bool) → (Fin (ops+1) → Option Bool) →
      Bool → MultiTapeMachine.Action k Bool (States S w.length N) (Fin (ops+1))
  | .inl i,_,_,_,_ =>
    if h : i.val < w.length then
      .step (goA (some (writeSt w N S (i.val+1)))) (liftL (some w[i.val]) (fun _ => none))
        (liftL 0 (fun _ => 0))
    else .query (Fin.last ops) (simSt N M.initial 1)
  | .inr (q,i),_,work,ans,bit =>
    let sym := ans (Fin.last ops)
    match M.tr q sym work (fun o => ans o.castSucc) bit with
    | .step a sy mv =>
      let e := shift i.val sym a.inputTape
      .step ⟨0,a.workTapes,a.output,a.state.map (fun q' => simSt N q' (moveInputPos i e))⟩
        (liftL none sy) (liftL e mv)
    | .query o nx => .query o.castSucc (simSt N nx i)

def ptm (M : MultiTapePTM k Bool S (Fin ops)) : MultiTapePTM k Bool (States S w.length N) (Fin (ops+1)) :=
  ⟨writeSt w N S 0,tr w N M⟩

def cfg {x : List Bool} (q : States S w.length N) (ch : Channel Bool) :
    Config k Bool (States S w.length N) (Fin (ops+1)) x :=
  ⟨Cfg.init q x,liftL ch (fun _ => {})⟩

variable {a x : List Bool}
def emb (h : a.length ≤ N) (c : Config k Bool S (Fin ops) a) :
    Config k Bool (States S w.length N) (Fin (ops+1)) x :=
  ⟨⟨c.tapes.state.map (fun q => simSt N q (pos a h c.tapes.inputPos)),1,c.tapes.workTapes,
    c.tapes.workTapePos,c.tapes.output⟩,liftL (headCh a c.tapes.inputPos) c.channels⟩

theorem emb_step (h : a.length ≤ N) (c : Config k Bool S (Fin ops) a) (ac : Turing.Action k Bool S)
    (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    let i := c.tapes.inputPos
    let e := shift i.val (inSym a i) ac.inputTape
    (emb w N (x := x) h c).step ⟨0,ac.workTapes,ac.output,
      ac.state.map (fun q => simSt N q (moveInputPos (pos a h i) e))⟩ (liftL none sy) (liftL e mv) =
      emb w N h (c.step ac sy mv) := by
  have hd := move_spec a h c.tapes.inputPos ac.inputTape
  refine Config.ext ?_ ?_
  · simp [emb,Config.step,Turing.Action.apply,hd.1]
  · funext o
    refine Fin.lastCases ?_ (fun o => ?_) o
    · simp [emb,Config.step,Turing.Action.apply,headCh,hd.2]
    · simp [emb,Config.step]

theorem emb_query (h : a.length ≤ N) (c : Config k Bool S (Fin ops) a)
    (o : Fin ops) (nx : S) (b : List Bool) :
    (emb w N (x := x) h c).receive o.castSucc (simSt N nx (pos a h c.tapes.inputPos)) b =
      emb w N h (c.receive o nx b) := by
  refine Config.ext rfl ?_
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have hn := (Fin.castSucc_lt_last o).ne'
    simp [emb,Config.receive,Function.update_of_ne hn]
  · by_cases hj : j=o
    · subst j; simp [emb,Config.receive]
    · have hh : j.castSucc ≠ o.castSucc := fun e => hj (Fin.castSucc_injective _ e)
      simp [emb,Config.receive,Function.update_of_ne hh,Function.update_of_ne hj]

variable (M : MultiTapePTM k Bool S (Fin ops)) {σ : Type}
  (O : Fin (ops+1) × List Bool → StateT σ PMF (List Bool))

theorem simulate (h : a.length ≤ N) : ∀ (T : ℕ) (c : Config k Bool S (Fin ops) a) (s : σ),
    ProbOracleComp.runWith O ((ptm w N M).runOracleConfigFrom T (emb w N (x := x) h c)) s =
    (ProbOracleComp.runWith (fun q => O (q.1.castSucc,q.2)) (M.runOracleConfigFrom T c) s).map
      (fun r => (emb w N h r.1,r.2)) := by
  intro T
  induction T with
  | zero => intro c s; rw [law_zero,law_zero,PMF.pure_map]
  | succ T ih =>
    intro c s
    cases hc : c.tapes.state with
    | none =>
      rw [law_halted _ _ _ _ _ (by simp [emb,hc]),law_halted _ _ _ _ _ hc,PMF.pure_map]
    | some q =>
      rw [law_succ_live (q := simSt N q (pos a h c.tapes.inputPos)) _ _ _ _ _ (by simp [emb,hc]),
        law_succ_live _ _ _ _ _ hc,PMF.map_bind]
      congr 1
      funext bit
      have hs : (emb w N (x := x) h c).answerSymbols (Fin.last ops) = c.tapes.inputSymbol := by
        simp [emb,Config.answerSymbols,sym_head,inputSymbol_eq_inSym]
      have hr : (fun o : Fin ops => (emb w N (x := x) h c).answerSymbols o.castSucc) = c.answerSymbols := by
        funext o; simp [emb,Config.answerSymbols]
      simp only [ptm,tr,simSt,hs,hr]
      change stepLaw _ _ _ _ _ (match M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
        | .step ac sy mv => _
        | .query o nx => _) = _
      cases he : M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step ac sy mv =>
        simp only [stepLaw]
        rw [inputSymbol_eq_inSym]
        have ee := emb_step w N (x := x) h c ac sy mv
        dsimp only [simSt] at ee
        simp only [show (pos a h c.tapes.inputPos).val = c.tapes.inputPos.val from rfl]
        rw [ee]; exact ih _ _
      | query o nx =>
        simp only [stepLaw]
        have eb : ((emb w N (x := x) h c).channels o.castSucc).queryBuffer = (c.channels o).queryBuffer := by simp [emb]
        rw [eb,PMF.map_bind]
        congr 1
        funext r
        have ee := emb_query w N (x := x) h c o nx r.1
        dsimp only [simSt] at ee
        rw [ee]; exact ih _ _

theorem cfg_step {x : List Bool} (q q' : States S w.length N)
    (chL : MultiTapeMachine.Channel Bool) (b : Option Bool) (d : SignType) :
    (cfg (k := k) (ops := ops) (x := x) w N q chL).step (goA (some q'))
        (liftL b (fun _ => none)) (liftL d (fun _ => 0)) =
      cfg w N q' ⟨chL.queryBuffer ++ b.toList, chL.answer, chL.answerPos + d⟩ := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · refine Cfg.ext rfl ?_ rfl rfl rfl
    show moveInputPos (1 : Fin (x.length + 2)) 0 = 1
    exact moveInputPos_zero _
  · funext o
    refine Fin.lastCases ?_ (fun o => ?_) o
    · simp [cfg, MultiTapeMachine.Config.step]
    · simp [cfg, MultiTapeMachine.Config.step]



/-- **The writing phase.** -/
theorem law_write (s : σ) : ∀ d i, i + d = w.length → ∀ rest,
    ProbOracleComp.runWith O ((ptm w N M).runOracleConfigFrom (d + rest)
      (cfg (x := x) w N (writeSt w N S i) ⟨w.take i, [], 0⟩)) s =
    ProbOracleComp.runWith O ((ptm w N M).runOracleConfigFrom rest
      (cfg (x := x) w N (writeSt w N S w.length) ⟨w, [], 0⟩)) s := by
  intro d
  induction d with
  | zero =>
    intro i h rest
    obtain rfl : i = w.length := by omega
    rw [Nat.zero_add, List.take_length]
  | succ d ih =>
    intro i h rest
    have hi : i < w.length := by omega
    have hmin : min i w.length = i := by omega
    rw [show d + 1 + rest = (d + rest) + 1 by omega]
    rw [law_succ_det (q := writeSt w N S i) (action := goA (some (writeSt w N S (i + 1))))
      (symbol := liftL (some w[i]) (fun _ => none)) (move := liftL 0 (fun _ => 0))]
    · rw [cfg_step]
      have key : ∀ ch : MultiTapeMachine.Channel Bool, ch = ⟨w.take (i + 1), [], 0⟩ →
          ProbOracleComp.runWith O ((ptm w N M).runOracleConfigFrom (d + rest)
            (cfg (x := x) w N (writeSt w N S (i + 1)) ch)) s =
          ProbOracleComp.runWith O ((ptm w N M).runOracleConfigFrom rest
            (cfg (x := x) w N (writeSt w N S w.length) ⟨w, [], 0⟩)) s := by
        rintro ch rfl
        exact ih (i + 1) (by omega) rest
      apply key
      refine MultiTapeMachine.Channel.ext ?_ rfl (by simp)
      show w.take i ++ [w[i]] = _
      exact (List.take_succ_eq_append_getElem hi).symm
    · rfl
    · intro bit
      simp [ptm,tr,writeSt,hmin,hi]

/-- **The query.** -/
theorem law_query (s : σ) (rest : ℕ) :
    ProbOracleComp.runWith O ((ptm w N M).runOracleConfigFrom (rest + 1)
      (cfg (x := x) w N (writeSt w N S w.length) ⟨w, [], 0⟩)) s =
    (O (Fin.last ops, w) s).bind fun r =>
      ProbOracleComp.runWith O ((ptm w N M).runOracleConfigFrom rest
        (cfg (x := x) w N (simSt N M.initial 1) ⟨[], r.1, 0⟩)) r.2 := by
  rw [law_succ_live (q := writeSt w N S w.length) _ _ _ _ _ rfl]
  have htr : ∀ bit, (ptm w N M).tr (writeSt w N S w.length)
      (cfg (k := k) (ops := ops) (x := x) w N (writeSt w N S w.length) ⟨w, [], 0⟩).tapes.inputSymbol
      (cfg (k := k) (ops := ops) (x := x) w N (writeSt w N S w.length) ⟨w, [], 0⟩).tapes.workTapeSymbols
      (cfg (k := k) (ops := ops) (x := x) w N (writeSt w N S w.length) ⟨w, [], 0⟩).answerSymbols bit =
      .query (Fin.last ops) (simSt N M.initial 1) := by
    intro bit
    simp [ptm, tr, writeSt]
  simp only [htr, stepLaw]
  have hb : ((cfg (k := k) (ops := ops) (x := x) w N (writeSt w N S w.length)
      ⟨w, [], 0⟩).channels (Fin.last ops)).queryBuffer = w := by simp [cfg]
  rw [PMF.bind_const, hb]
  congr 1
  funext r
  congr 2
  refine MultiTapeMachine.Config.ext rfl ?_
  funext o
  refine Fin.lastCases ?_ (fun o => ?_) o
  · simp [cfg, MultiTapeMachine.Config.receive]
  · have : o.castSucc ≠ Fin.last ops := (Fin.castSucc_lt_last o).ne
    simp [cfg, MultiTapeMachine.Config.receive, Function.update_of_ne this]


theorem initial_emb (a : List Bool) (ha : a.length ≤ N) :
    cfg (x := x) w N (simSt N M.initial 1) ⟨[],a,0⟩ =
      emb w N ha (M.initialConfig a) := by
  refine Config.ext ?_ ?_
  · refine Cfg.ext ?_ rfl rfl rfl rfl
    congr 2
  · funext o
    refine Fin.lastCases ?_ (fun o => ?_) o
    · simp [cfg,emb,headCh,MultiTapeMachine.initialConfig,Cfg.init,Fin.val_one]
    · simp [cfg,emb,MultiTapeMachine.initialConfig]

open Classical in
noncomputable def machine (A : Machine ops) : Machine (ops+1) :=
  Machine.ofPTMOps (ptm w N A.machine) (w.length + (A.time+1))

theorem machine_law (A : Machine ops) (s : σ)
    (h : ∀ r ∈ (O (Fin.last ops,w) s).support,r.1.length ≤ N) :
    (machine w N A).runWith O x s = (O (Fin.last ops,w) s).bind fun r =>
      A.runWith (fun q => O (q.1.castSucc,q.2)) r.1 r.2 := by
  rw [machine,Machine.runWith_ofPTMOps,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map]
  have hi : (ptm w N A.machine).initialConfig x =
      cfg (x := x) w N (writeSt w N _ 0) ⟨w.take 0,[],0⟩ := by
    refine Config.ext rfl ?_
    funext o; refine Fin.lastCases ?_ (fun o => ?_) o <;> simp [cfg] <;> rfl
  rw [hi,law_write w N A.machine O s w.length 0 (by omega),law_query,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [initial_emb w N A.machine r.1 (h r hr),simulate,PMF.map_comp,Machine.runWith,
    MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map]
  rfl

def factor (_ops wl N : ℕ) : ℕ := wl + 2 + 3*(wl+N+3)*(7+(wl+N+3))

theorem machine_cost (A : Machine ops) :
    (machine w N A).cost ≤ factor ops w.length N * A.cost := by
  let K := w.length+N+3
  let S' := Fintype.card (States (Fin A.states) w.length N)
  have hpos : 1 ≤ A.states := Fin.pos A.machine.initial
  have hcard : S' ≤ K*A.states := by
    simp only [S',States,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,K]
    nlinarith [Nat.mul_le_mul_left (w.length+1) hpos]
  have hd : (machine w N A).descLen =
      6*S'*3^A.tapes*3^(ops+1)*Machine.entryBits A.tapes S' (ops+1) := by
    rw [machine,Machine.descLen_ofPTMOps]
  have he : Machine.entryBits A.tapes S' (ops+1) ≤
      (7+K)*Machine.entryBits A.tapes A.states ops := by
    have h1 := size_add_le' ops 1
    have h2 := Nat.size_le_size hcard
    have h3 := size_mul_le' K A.states
    have h4 : Nat.size 1 = 1 := by decide
    have h5 : Nat.size K ≤ K := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [Machine.entryBits] at *
    nlinarith
  have hD : (machine w N A).descLen ≤ 3*K*(7+K)*A.descLen := by
    rw [hd,Machine.descLen,pow_succ]
    calc _ ≤ 6*(K*A.states)*3^A.tapes*(3^ops*3)*
        ((7+K)*Machine.entryBits A.tapes A.states ops) := by gcongr
         _ = _ := by ring
  have hc := A.one_le_cost
  have ht : (machine w N A).time = w.length + (A.time+1) := rfl
  unfold Machine.cost at hc ⊢
  rw [ht]
  change _ ≤ (w.length + 2 + 3*K*(7+K))*(A.time+A.descLen)
  have h1 := Nat.mul_le_mul_left (w.length+1) hc
  have h2 := Nat.mul_le_mul_left (3*K*(7+K)) (Nat.le_add_left A.descLen A.time)
  linarith [show (w.length+2+3*K*(7+K))*(A.time+A.descLen) =
    (w.length+1)*(A.time+A.descLen) + (A.time+A.descLen) + 3*K*(7+K)*(A.time+A.descLen) by ring]

noncomputable def kit : LamportR.QFetchKit factor where
  F _ w N A := machine w N A
  law _ w N A _ O _ s := machine_law w N O A s
  cost_le _ w N A := machine_cost w N A

end Foundations.QFetchU
