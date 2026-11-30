import Definitions.Def_Foundations_ThresholdGapPivot

/-! An oracle adversary for the single-challenge gap game. Public calls choose
a known branch of encryption; they still register the AD and share the actual
server ledger with the unique challenge. Setup and partial decryption are
available throughout. The wrapper never reads keys or ledger state. -/
namespace Foundations.ThresholdGapSingleHost
open SigabaNeo Cslib ThresholdGapGames ThresholdGapPivot
abbrev Request := Sum Query (Bool × Query)
abbrev HostState := Bool × State
variable (scope : Word → Word → Word)
noncomputable def host (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (hidden : Bool)
    (q : Request) (s : HostState) : PMF (Word × HostState) :=
  match q with
  | .inl req => if s.1 then PMF.pure ([],s) else
      (scopedOracle scope p f hidden req s.2).map fun z => (z.1,true,z.2)
  | .inr (r,req) => (scopedOracle scope p f false (mask p r req) s.2).map fun z => (z.1,s.1,z.2)

def request (j n : ℕ) (q : Query) : Request :=
  if n=j then .inl q else .inr (decide (n<j),q)
def raw (j : ℕ) (q : Query) (n : ℕ) : ProbOracleComp (fun _ : Request => Word) (Word × ℕ) :=
  (fun w => (w,n+1)) <$> ProbOracleComp.query (request j n q)
def wrapper {α : Type} (j : ℕ) (A : ProbOracleComp (fun _ : Query => Word) α) :
    StateT ℕ (ProbOracleComp (fun _ : Request => Word)) α :=
  OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) (raw j)) A

def tracked (j n : ℕ) (s : State) : HostState := (decide (j<n),s)
def joined {α : Type} (z : (α × ℕ) × HostState) := (z.1.1,z.1.2,z.2.2)

theorem one (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (b : Bool) (j n : ℕ) (q : Query) (s : State) :
    host scope p f b (request j n q) (tracked j n s)=
      (scopedOracle scope p f (decide (n<j+b.toNat)) q s).map fun z => (z.1,tracked j (n+1) z.2) := by
  by_cases h : n=j
  · subst n;cases b <;> simp [host,request,tracked]
  · have same : (j<n) ↔ (j<n+1) := by omega
    have bit : (n<j) ↔ n<j+b.toNat := by cases b <;> simp <;> omega
    simp only [request,if_neg h,host,tracked,mask_law,same,bit]

theorem execute {α : Type} (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (b : Bool) (j : ℕ)
    (A : ProbOracleComp (fun _ : Query => Word) α) (n : ℕ) (s : State) :
    (ProbOracleComp.runWith (host scope p f b) (wrapper j A n) (tracked j n s)).map joined =
      ProbOracleComp.runWith (counted scope p f (fun l => decide (l<j+b.toNat))) A (n,s) := by
  induction A using ProbOracleComp.induction generalizing n s with
  | pure a =>
    change (ProbOracleComp.runWith _ (pure (a,n)) _).map joined=_
    simp [ProbOracleComp.runWith_pure,joined,tracked]
  | sample_bind k cont ih =>
    simp only [wrapper,OracleComp.interpret_bind,ProbOracleComp.sample_unifFin,OracleComp.interpret_query,OracleComp.sumHandler]
    change (ProbOracleComp.runWith _ ((ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a => pure (a,n)) >>=
      fun z => wrapper j (cont z.1) z.2) _).map joined=
        ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) (n,s)
    simp only [bind_assoc,pure_bind,ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind q cont ih =>
    simp only [wrapper,OracleComp.interpret_bind,ProbOracleComp.query,OracleComp.interpret_query,OracleComp.sumHandler]
    change (ProbOracleComp.runWith _ (raw j q n >>= fun z => wrapper j (cont z.1) z.2) _).map joined=
      ProbOracleComp.runWith _ (ProbOracleComp.query (spec:=fun _ : Query => Word) q >>= cont) (n,s)
    simp only [raw,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
      one,PMF.bind_map,PMF.map_bind,Function.comp_apply,Prod.map,id_eq,counted,ih,Function.comp_def]

noncomputable def attack (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (A : Machine 3) (j : ℕ) (b : Bool) :=
  outputsOne ((ProbOracleComp.runWith (host scope p f b)
    (wrapper j (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) 0) (false,{})).map joined)

theorem reduction (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (A : Machine 3) :
    |outputsOne (A.runWith (scopedOracle scope p f false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (scopedOracle scope p f true) (ThresholdDec.paramsWord p) {})| ≤
      ∑ j ∈ Finset.range A.time, |attack scope p f A j false-attack scope p f A j true| := by
  have law (j : ℕ) (b : Bool) : attack scope p f A j b=value p A (pivot scope p f j b) := by
    unfold attack value
    rw [adjacent]
    apply congrArg outputsOne
    rw [←show tracked j 0 ({} : State)=(false,{}) by simp [tracked]]
    exact execute scope p f b j (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) 0 {}
  simpa only [law] using loss scope p f A

def pairKey (c d : Word) := encodeTuple [c,d]

theorem pairKey_injective (c d c' d' : Word) (h : pairKey c d=pairKey c' d') : c=c' ∧ d=d' := by
  have e := congrArg (decodeArgs 2) h
  have read (x y : Word) : decodeArgs 2 (pairKey x y)=some [x,y] := CPACipher.decodeArgs_encodeTuple [x,y]
  rw [read,read] at e
  simpa using e

theorem full (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (A : Machine 3) :
    |outputsOne (A.runWith (scopedOracle pairKey p f false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (scopedOracle pairKey p f true) (ThresholdDec.paramsWord p) {})| ≤
      ∑ j ∈ Finset.range A.time, |attack pairKey p f A j false-attack pairKey p f A j true| := by
  exact reduction pairKey p f A

theorem adOnly (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (A : Machine 3) :
    |outputsOne (A.runWith (decOracle p f false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p f true) (ThresholdDec.paramsWord p) {})| ≤
      ∑ j ∈ Finset.range A.time, |attack (fun _ d => d) p f A j false-attack (fun _ d => d) p f A j true| := by
  exact reduction (fun _ d => d) p f A

end Foundations.ThresholdGapSingleHost
