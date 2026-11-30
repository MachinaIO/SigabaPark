import Definitions.Def_Foundations_CounterImpersonation
import Definitions.Def_Foundations_Impl_CarterWegmanPoly
/-! Boneh–Shoup Theorem 18.4. The oracle uses the deterministic PRF output at the actual counter. No finite-stream exhaustion rule appears in the online game. The proof compares this game with q+1 stream blocks when the adversary makes at most q listen calls. The first successful verification ends the game. -/
namespace Foundations.CounterOnline
open SigabaNeo SigabaNeo.Lattices.Algo Cslib StreamSessions
def listenCharge (q : Fin 2 × Word) : ℕ := if q.1=0 then 1 else 0
abbrev Listens (c : SessionGuess.P) := OracleComp.IsCostBounded (Sum.elim (fun _ => 0) listenCharge) c
def transition (F : ℕ → Word) (q : Fin 2 × Word) : Option ℕ → Word × Option ℕ
  | none => ([],none)
  | some i => if q.1=0 then (F i,some (i+1)) else if q.2=F i then ([true],none) else ([false],some i)
noncomputable def live (F : ℕ → Word) (q : Fin 2 × Word) (st : Option ℕ) := PMF.pure (transition F q st)
noncomputable def value (p : PRF.Params) (I : Impl PRF.sig) (k : Word) (i : ℕ) : Word :=
  (CarterWegmanPoly.eval_pure p I k (toBits p.inLen i)).choose
noncomputable def win (p : PRF.Params) (I : Impl PRF.sig) (A : Machine 2) (pub : Word) :=
  (((uniformWord p.keyLen).bind fun k => (A.runWith (live (value p I k)) pub (some 0)).map fun z => z.2.isNone) true).toReal

def portion (F : ℕ → Word) (i : ℕ) (n : ℕ) := List.ofFn (fun j : Fin n => F (i+j.val))
theorem cons_portion (F : ℕ → Word) (i n : ℕ) : portion F i (n+1)=F i::portion F (i+1) n := by
  rw [portion,List.ofFn_succ]
  simp [portion,Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
def shadow (F : ℕ → Word) (n : ℕ) (st : Option ℕ) : StreamSessions.State := st.map fun i => portion F i n
noncomputable def event (F : ℕ → Word) (c : SessionGuess.P) (st : Option ℕ) :=
  (ProbOracleComp.runWith (live F) c st).map fun z => z.2.isNone

theorem agrees (F : ℕ → Word) (c : SessionGuess.P) (b : ℕ) (h : Listens c b) (n : ℕ) (room : b<n)
    (st : Option ℕ) : event F c st=SessionGuess.event c (shadow F n st) := by
  induction c generalizing b n st with
  | pure a => cases st <;> simp [event,SessionGuess.event,shadow]
  | liftBind q k ih =>
    obtain ⟨fits,rest⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    cases q with
    | inl j =>
      change event F (OracleComp.query (Sum.inl j) >>= k) st=SessionGuess.event (OracleComp.query (Sum.inl j) >>= k) _
      rw [←ProbOracleComp.sample_unifFin]
      simp only [event,SessionGuess.event,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
      apply congrArg (PMF.bind _);funext y
      exact ih y b (by simpa using rest y) n room st
    | inr q =>
      change event F (ProbOracleComp.query q >>= k) st=SessionGuess.event (ProbOracleComp.query q >>= k) _
      rw [SessionGuess.query]
      have e : event F (ProbOracleComp.query q >>= k) st =
          event F (k (transition F q st).1) (transition F q st).2 := by
        simp [event,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,live]
      rw [e]
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      cases st with
      | none => exact ih [] (b-listenCharge q) (rest _) (n+1) (by omega) none
      | some i =>
        by_cases op : q.1=0
        · have pos : 1≤b := by simpa [listenCharge,op] using fits
          simpa [transition,shadow,cons_portion,step,op] using
            ih (F i) (b-1) (by simpa [listenCharge,op] using rest (F i)) n (by omega) (some (i+1))
        · by_cases eq : q.2=F i
          · simpa [transition,shadow,cons_portion,step,op,eq] using
              ih [true] b (by simpa [listenCharge,op] using rest [true]) (n+1) room none
          · simpa [transition,shadow,cons_portion,step,op,eq] using
              ih [false] b (by simpa [listenCharge,op] using rest [false]) (n+1) room (some i)

theorem split_blocks (m : ℕ) (xs : List Word) (ok : ∀ x∈xs,x.length=m) :
    SessionHybrid.blocks m xs.length xs.flatten=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := ok x (.head _)
    have tail := ih (fun v hv => ok v (.tail _ hv))
    simp only [List.length_cons,List.flatten_cons,SessionHybrid.blocks]
    rw [←h,List.take_left,List.drop_left,h,tail]

theorem collect (p : PRF.Params) (I : Impl PRF.sig) (k : Word) (xs : List ℕ) :
    PRFOutputBlocks.collect p (PRF.eval p I k) (xs.map (toBits p.inLen)) =
      PMF.pure ((xs.map (value p I k)).flatten) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have law : PRF.eval p I k (toBits p.inLen i)=PMF.pure (value p I k i) := (CarterWegmanPoly.eval_pure ..).choose_spec
    simp [PRFOutputBlocks.collect,PRF.evalOracle,law,ih]
theorem stream_eq (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen) :
    TokenPrediction.stream s p I q ht = (uniformWord p.keyLen).map (fun k => (portion (value p I k) 0 (q+1)).flatten) := by
  rw [TokenPrediction.issued_stream,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _);funext k
  simpa [portion,List.map_ofFn,Function.comp_def] using collect p I k (List.ofFn (fun j : Fin (q+1) => j.val))

theorem live_eq (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen) (wf : PRF.WellFormed p I)
    (A : Machine 2) (pub : Word) (cap : Listens (A.machine.runOracle A.time pub) q) :
    win p I A pub = SessionGuess.wins A pub p.outLen (q+1) (TokenPrediction.stream s p I q ht) := by
  unfold win SessionGuess.wins
  rw [stream_eq,PMF.bind_map]
  congr 2
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  let F := value p I k
  have width (i : ℕ) : (F i).length=p.outLen := by
    apply wf k (toBits p.inLen i) (BitString.length_of_mem_support_uniformList hk) (length_toBits ..)
    rw [(CarterWegmanPoly.eval_pure p I k (toBits p.inLen i)).choose_spec]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  let xs := portion F 0 (q+1)
  have ll : xs.length=q+1 := by simp [xs,portion]
  have ww : ∀ x∈xs,x.length=p.outLen := by
    intro x hx; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx;exact width _
  have e := split_blocks p.outLen xs ww
  rw [ll] at e
  change event F _ (some 0)=SessionGuess.event _ (some (SessionHybrid.blocks p.outLen (q+1) xs.flatten))
  rw [e];exact agrees F _ q cap _ (by omega) (some 0)
end Foundations.CounterOnline
