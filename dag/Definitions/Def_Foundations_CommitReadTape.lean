import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_Commitment
import Definitions.Def_Foundations_StreamCipher_Reduction
import Definitions.Def_Foundations_CPACipher
import Definitions.Def_Foundations_SemanticGuess

/-! Boneh–Shoup §3.12. A one-channel receiver has the public setup on its input
and the honest commitment on its answer tape. Prepending the fixed hiding query
preserves both tapes and every subsequent transition of the receiver. -/
namespace Foundations.CommitReadTape
open SigabaNeo SigabaNeo.Inline Cslib Turing MultiTapeMachine Foundations.QFetch

variable {k : ℕ} {S : Type} (w : List Bool)
abbrev States (S : Type) (l : ℕ) := Fin (l+1) ⊕ S
def writeSt (S : Type) (j : ℕ) : States S w.length := .inl ⟨min j w.length,by omega⟩
def ptm (M : MultiTapePTM k Bool S (Fin 1)) : MultiTapePTM k Bool (States S w.length) (Fin 1) where
  initial := writeSt w S 0
  tr
    | .inl i,_,_,_,_ =>
      if h : i.val < w.length then
        .step (goA (some (writeSt w S (i.val+1)))) (fun _ => some w[i.val]) (fun _ => 0)
      else .query 0 (.inr M.initial)
    | .inr q,inp,work,ans,bit => (M.tr q inp work ans bit).mapState Sum.inr

def cfg {x : List Bool} (q : States S w.length) (ch : Channel Bool) :
    Config k Bool (States S w.length) (Fin 1) x :=
  ⟨Cfg.init q x,fun _ => ch⟩

variable {x : List Bool} (M : MultiTapePTM k Bool S (Fin 1)) {σ : Type}
  (O : Fin 1 × List Bool → StateT σ PMF (List Bool))

theorem cfg_step (q q' : States S w.length) (ch : Channel Bool) (b : Option Bool) :
    (cfg (k := k) (x := x) w q ch).step (goA (some q')) (fun _ => b) (fun _ => 0) =
      cfg w q' ⟨ch.queryBuffer ++ b.toList,ch.answer,ch.answerPos⟩ := by
  refine Config.ext ?_ ?_
  · refine Cfg.ext rfl ?_ rfl rfl rfl
    show moveInputPos (1 : Fin (x.length+2)) 0 = 1
    exact moveInputPos_zero _
  · funext o; simp [cfg,Config.step]
theorem law_write (s : σ) : ∀ d i, i + d = w.length → ∀ rest,
    ProbOracleComp.runWith O ((ptm w M).runOracleConfigFrom (d + rest)
      (cfg (x := x) w (writeSt w S i) ⟨w.take i, [], 0⟩)) s =
    ProbOracleComp.runWith O ((ptm w M).runOracleConfigFrom rest
      (cfg (x := x) w (writeSt w S w.length) ⟨w, [], 0⟩)) s := by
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
    rw [law_succ_det (q := writeSt w S i) (action := goA (some (writeSt w S (i + 1))))
      (symbol := fun _ => some w[i]) (move := fun _ => 0)]
    · rw [cfg_step]
      have key : ∀ ch : MultiTapeMachine.Channel Bool, ch = ⟨w.take (i + 1), [], 0⟩ →
          ProbOracleComp.runWith O ((ptm w M).runOracleConfigFrom (d + rest)
            (cfg (x := x) w (writeSt w S (i + 1)) ch)) s =
          ProbOracleComp.runWith O ((ptm w M).runOracleConfigFrom rest
            (cfg (x := x) w (writeSt w S w.length) ⟨w, [], 0⟩)) s := by
        rintro ch rfl
        exact ih (i + 1) (by omega) rest
      apply key
      refine MultiTapeMachine.Channel.ext ?_ rfl (by simp)
      show w.take i ++ [w[i]] = _
      exact (List.take_succ_eq_append_getElem hi).symm
    · rfl
    · intro bit
      simp [ptm,writeSt,hmin,hi]


def ready (M : MultiTapePTM k Bool S (Fin 1)) (x c : List Bool) : Config k Bool S (Fin 1) x :=
  ⟨Cfg.init M.initial x,fun _ => ⟨[],c,0⟩⟩

theorem law_query (s : σ) (t : ℕ) :
    ProbOracleComp.runWith O ((ptm w M).runOracleConfigFrom (t+1)
      (cfg (x := x) w (writeSt w S w.length) ⟨w,[],0⟩)) s =
    (O (0,w) s).bind fun z =>
      (ProbOracleComp.runWith O (M.runOracleConfigFrom t (ready M x z.1)) z.2).map
        (fun u => (u.1.mapState Sum.inr,u.2)) := by
  rw [law_succ_live (q := writeSt w S w.length) _ _ _ _ _ rfl]
  have ht : ∀ bit, (ptm w M).tr (writeSt w S w.length)
      (cfg (k := k) (x := x) w (writeSt w S w.length) ⟨w,[],0⟩).tapes.inputSymbol
      (cfg (k := k) (x := x) w (writeSt w S w.length) ⟨w,[],0⟩).tapes.workTapeSymbols
      (cfg (k := k) (x := x) w (writeSt w S w.length) ⟨w,[],0⟩).answerSymbols bit =
        .query 0 (.inr M.initial) := by intro bit; simp [ptm,writeSt]
  simp only [ht,stepLaw,PMF.bind_const]
  change (O (0,w) s).bind _ = _
  congr 1
  funext z
  have e : (cfg (k := k) (x := x) w (writeSt w S w.length) ⟨w,[],0⟩).receive 0
      (.inr M.initial) z.1 = (ready M x z.1).mapState Sum.inr := by
    refine Config.ext rfl ?_
    funext o
    have : o = 0 := Subsingleton.elim _ _
    subst o
    simp [cfg,ready,Config.receive,Config.mapState]
  rw [e]
  have sim := MultiTapeMachine.runConfigFrom_mapState (input := x) (Choose := ReaderT Bool Id)
    (spec := probOracleSpec (fun _ : Fin 1 × List Bool => List Bool)) M (ptm w M)
    (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun _ _ => by simp only [Functor.map_map]; rfl)
    (fun op word => ProbOracleComp.query (op,word)) Sum.inr (fun _ _ _ _ => rfl)
  rw [show (ptm w M).runOracleConfigFrom t ((ready M x z.1).mapState Sum.inr) =
    Config.mapState Sum.inr <$> M.runOracleConfigFrom t (ready M x z.1) from sim t _,ProbOracleComp.runWith_map]
  rfl

noncomputable def wrap (A : Machine 1) : Machine 1 :=
  Machine.ofPTMOps (ptm w A.machine) (w.length+(A.time+1))

noncomputable def read (A : Machine 1) (x c : List Bool)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (s : σ) : PMF (List Bool × σ) :=
  (ProbOracleComp.runWith O (A.machine.runOracleConfigFrom A.time (ready A.machine x c)) s).map
    (fun z => (z.1.tapes.output,z.2))

theorem wrap_law (A : Machine 1) (s : σ) :
    (wrap w A).runWith O x s = (O (0,w) s).bind fun z => read A x z.1 O z.2 := by
  rw [wrap,Machine.runWith_ofPTMOps,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map]
  rw [show (ptm w A.machine).initialConfig x = cfg w (writeSt w _ 0) ⟨w.take 0,[],0⟩ from rfl,
    law_write _ _ _ _ w.length 0 (by omega),law_query,PMF.map_bind]
  congr 1
  funext z
  rw [PMF.map_comp]
  rfl


def request := encodeTuple [[false],[true]]

theorem cost_wrap (A : Machine 1) : (wrap request A).cost ≤ 100*A.cost := by
  have hl : request.length = 6 := by decide
  have ha : 1 ≤ A.states := Fin.pos A.machine.initial
  let n := Fintype.card (States (Fin A.states) request.length)
  have hn : n = 7+A.states := by simp [n,States,hl]
  have hn' : n ≤ 8*A.states := by omega
  have hd : (wrap request A).descLen = 6*n*3^A.tapes*3^1*Machine.entryBits A.tapes n 1 := by
    rw [wrap,Machine.descLen_ofPTMOps]
  have he : Machine.entryBits A.tapes n 1 ≤ 10*Machine.entryBits A.tapes A.states 1 := by
    have h1 := Nat.size_le_size hn'
    have h2 := size_mul_le' 8 A.states
    have h3 : Nat.size 8 = 4 := by decide
    simp only [Machine.entryBits] at *
    omega
  have hD : (wrap request A).descLen ≤ 80*A.descLen := by
    rw [hd,Machine.descLen]
    calc _ ≤ 6*(8*A.states)*3^A.tapes*3^1*(10*Machine.entryBits A.tapes A.states 1) := by gcongr
         _ = _ := by ring
  have hc := A.one_le_cost
  have ht : (wrap request A).time = 6+(A.time+1) := by change request.length+_ = _; rw [hl]
  unfold Machine.cost at hc ⊢
  omega

/-- Alice's real computation with public setup and the incoming commitment.
Any further requests receive the empty word. -/
noncomputable def response (A : Machine 1) (p : Commitment.Params) (pp c : List Bool) : PMF Bool :=
  SemanticGuess.outputBit (read A (Commitment.advInput p pp) c
    (fun _ (_ : Unit) => PMF.pure ([],())) ())

noncomputable def guess (p : Commitment.Params) (im : Impl Commitment.sig) (A : Machine 1)
    (b : Bool) : PMF Bool :=
  (Commitment.setup p im).bind fun pp =>
    (Commitment.commit p im pp [b]).bind fun co => response A p pp co.1

theorem hiding_game (p : Commitment.Params) (im : Impl Commitment.sig) (A : Machine 1)
    (hm : 1 ∈ p.msgLens) (b : Bool) :
    SemanticGuess.outputBit (Commitment.hidExp p im b (wrap request A)) = guess p im A b := by
  unfold Commitment.hidExp SemanticGuess.outputBit guess
  rw [PMF.map_bind]
  congr 1
  funext pp
  have hd := CPACipher.decodeArgs_encodeTuple [[false],[true]]
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd] at hd
  have ho : Commitment.hidOracle p im b pp (0,request) false =
      (Commitment.commit p im pp [b]).map (fun co => (co.1,true)) := by
    cases b <;> simp [Commitment.hidOracle,request,hd,Commitment.IsMsg,HasLen,hm]
  rw [wrap_law,ho,PMF.bind_map,PMF.map_bind]
  congr 1
  funext co
  unfold read response SemanticGuess.outputBit
  have e := OneShot.runWith_relabel
    (fun (_ : Fin 1 × List Bool) (_ : Unit) => PMF.pure (([] : List Bool),()))
    (Commitment.hidOracle p im b pp) (fun _ => true)
    (by intro q s; simp [Commitment.hidOracle])
    (A.machine.runOracleConfigFrom A.time (ready A.machine (Commitment.advInput p pp) co.1)) ()
  simp only [Function.comp_apply] 
  rw [e]
  simp only [read,PMF.map_comp]
  rfl

theorem receiver (p : Commitment.Params) (im : Impl Commitment.sig) (hm : 1 ∈ p.msgLens)
    (hh : Commitment.Hiding p im) (A : Machine 1) :
    let output := (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b =>
      (guess p im A b).map fun r => b ^^ r
    |(output false).toReal - 1/2| ≤ Real.sqrt (100*(A.cost : ℝ)/2^p.secBits)/2 := by
  intro output
  have eq : output false = SemanticGuess.experiment (guess p im A) true := by
    simp only [output,SemanticGuess.experiment,PMF.bind_apply]
    congr 1
    funext b
    congr 1
    simp only [PMF.map_apply]
    congr 1
    funext r
    cases b <;> cases r <;> simp
  have h := hh (wrap request A)
  unfold IndistBits at h
  rw [← SemanticGuess.output_probability, ← SemanticGuess.output_probability (Commitment.hidExp p im true _),
    hiding_game p im A hm false, hiding_game p im A hm true] at h
  have he : |((guess p im A false) true).toReal - ((guess p im A true) true).toReal| ≤
      Real.sqrt (100*(A.cost : ℝ)/2^p.secBits) := by
    apply (le_of_eq (Real.sqrt_sq_eq_abs _).symm).trans
    apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    exact h.trans (by exact_mod_cast cost_wrap A)
  rw [SemanticGuess.advantage, ← eq] at he
  linarith
end Foundations.CommitReadTape
