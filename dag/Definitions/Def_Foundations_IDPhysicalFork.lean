import Definitions.Def_Foundations_IDCompiledPass
/-! # Named-session forking with a single compiled pass machine
Both invocations use the same transition table and private input. The host
splices the challenge bank at the nominated position. The verifier and
extractor are the actual Sigma interface evaluations. -/
namespace Foundations.IDPhysicalFork
open SigabaNeo SigabaNeo.Inline Cslib Probability IDNamedFork IDBankRouting
open SigabaNeo.Tape.Prog Turing.MultiTapeTM
def splitRev : W → W × W
  | a::b::tail => if a=b then let t := splitRev tail; (a::t.1,t.2) else ([],tail)
  | _ => ([],[])
private theorem sep (u o : W) : splitRev (dbl u ++ true::false::o)=(u,o) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [splitRev,ih]
def fields : ℕ → W → List W
  | 0,_ => []
  | n+1,w => if w=[] then [] else unframe w :: fields n (dropFrame w)
private theorem frames (n : ℕ) (l : List W) : fields n (encodeTuple l)=l.take n := by
  induction n generalizing l with
  | zero => simp [fields]
  | succ n ih =>
    cases l with
    | nil => simp [fields,encodeTuple_nil]
    | cons x l =>
      have nz : encodeTuple (x::l)≠[] := by simp [encodeTuple_cons,frame]
      simp [fields,nz,encodeTuple_cons,ih]
def decode (r : ℕ) (w : W) : W × List W :=
  let z := splitRev w.reverse
  (z.2.reverse, fields r (unframe (dropFrame (dropFrame z.1.reverse))))
theorem decode_run {h : ℕ} (r : ℕ) (out src : W) (rem : List (C h)) (l : List W) :
    decode r (pairOut out (enc (src,rem,l)))=(out,l.take r) := by
  unfold decode pairOut
  simp only [List.reverse_append,List.reverse_cons,reverse_dbl,List.append_assoc,List.nil_append,List.cons_append,sep,List.reverse_reverse]
  simp [enc,encodeTuple_cons,encodeTuple_nil,IDChallengeBankTape.history,frames]
open Classical in
theorem judge_take {r : ℕ} (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (y : R.Y) (v : Fin r → C p.chalLen) (o : W) (l : List W) :
    IDNativeForkGame.judge R p J y v (o,l.take r)=IDNativeForkGame.judge R p J y v (o,l) := by
  unfold IDNativeForkGame.judge
  cases e : IDRepeatedHost.readSlot (r:=r) o with
  | none => rfl
  | some pr =>
    obtain ⟨i,z⟩ := pr
    simp [List.getElem?_take_of_lt i.isLt,i.isLt]
noncomputable def trial {r : ℕ} (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (A : Machine 1) (N : ℕ) (s : R.Y × W × W) (v : Fin r → C p.chalLen) :=
  let src := IDPairLoader.outer s.2.2 s.2.1
  ((IDCompiledPass.machine A N r p.chalLen).run (enc (src,List.ofFn v,[]))).map
    (fun w => IDNativeForkGame.judge R p J s.1 v (decode r w))
theorem trial_eq {r : ℕ} (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (A : Machine 1) (N : ℕ) (s : R.Y × W × W) (v : Fin r → C p.chalLen)
    (len : (IDPairLoader.outer s.2.2 s.2.1).length≤N) :
    trial R p J A N s v=PMF.pure (pass R p J A s v) := by
  rw [trial,IDCompiledPass.execution _ _ _ _ _ len,PMF.pure_map,decode_run,List.take_take,min_self,judge_take]
  rfl
open Classical in
noncomputable def fork (r : ℕ) (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (A : Machine 1) (N : ℕ) (views : PMF (R.Y × W)) : PMF (Option (Fin r × Pass R.Y × Pass R.Y)) := do
  let s ← seeds A views
  let v ← PMF.uniformOfFintype (Fin r → C p.chalLen)
  let v' ← PMF.uniformOfFintype (Fin r → C p.chalLen)
  let a ← trial R p J A N s v
  match a.1 with
  | none => return none
  | some j =>
    let b ← trial R p J A N s (Forking.splice j v v')
    return if b.1=some j ∧ v j≠v' j then some (j,a.2,b.2) else none
open Classical in
theorem coupled (r : ℕ) (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (A : Machine 1) (N : ℕ) (views : PMF (R.Y × W))
    (len : ∀ s∈(seeds A views).support,(IDPairLoader.outer s.2.2 s.2.1).length≤N) :
    fork r R p J A N views=Forking.fork (seeds A views) (pass (r:=r) R p J A) := by
  unfold fork Forking.fork
  apply PMF.bind_congr_on_support
  intro s hs
  apply congrArg (PMF.bind _)
  funext v
  apply congrArg (PMF.bind _)
  funext v'
  change (trial R p J A N s v).bind _=_
  rw [trial_eq _ _ _ _ _ _ _ (len s hs),PMF.pure_bind]
  cases e : (pass R p J A s v).1 <;> simp [trial_eq _ _ _ _ _ _ _ (len s hs),e]
theorem security {r : ℕ} (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (J : Impl SigmaProtocol.sig)
    (ss : SigmaProtocol.SpecialSound R p J) (A : Machine 1) (N : ℕ) (views : PMF (R.Y × W))
    (len : ∀ s∈(seeds A views).support,(IDPairLoader.outer s.2.2 s.2.1).length≤N) :
    let ε := (IDNativeForkGame.game r R p J A views true).toReal
    ε^2/r-ε/2^p.chalLen≤((fork r R p J A N views).bind (extractPass R p J) true).toReal := by
  rw [coupled _ _ _ _ _ _ _ len]
  exact IDNativeForkGame.security R p J ss A views
end Foundations.IDPhysicalFork
