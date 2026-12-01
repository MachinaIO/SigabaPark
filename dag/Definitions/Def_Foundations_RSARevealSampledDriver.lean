import Definitions.Def_Foundations_RSARevealTimeoutDriver

/-! # Sampling and serving an interactive RSA blinding table
The modulus and challenge are retained during rejection sampling. A failed slot
aborts the simulation. Otherwise the driver computes the public images before
running the adversary, and answers its reveal requests from the sampled rows. -/
namespace Foundations.RSARevealSampledDriver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GGMHM RSAHashWires RSAHashStages
abbrev W := List Bool
def valid (w n : ℕ) (r : W) := r=[] ∨ r.length=w ∧ val r<n

theorem supportCalls (M : Machine) (xs : List W) (cond : W → Prop)
    (h : ∀ x∈xs,∀ r∈(M.run x).support,cond r) (rs : List W)
    (hr : rs∈(RevocationTree.Batch.allCalls M xs).support) :
    rs.length=xs.length ∧ ∀ r∈rs,cond r := by
  induction xs generalizing rs with
  | nil => have e : rs=[] := by simpa [RevocationTree.Batch.allCalls] using hr
           simp [e]
  | cons x xs ih =>
    obtain ⟨r,hone,hmapped⟩:=(PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨ss,hs,rfl⟩:=(PMF.mem_support_map_iff ..).mp hmapped
    obtain ⟨len,each⟩:=ih (fun y hy => h y (.tail _ hy)) ss hs
    exact ⟨by simp [len],fun z hz => (List.mem_cons.mp hz).elim (fun eq => eq ▸ h x (.head _) r hone) (each z)⟩

theorem accepted (w e b T n u : ℕ) (hn : 1<n) (hw : n<2^w) (hu : u<n) (hb : b<n)
    (r : W) (hr : r∈((RSARevealRetryMachine.machine w e b T).run (RSABlinderTrial.input w n u)).support) :
    valid w n r := by
  let M:=RSABlinderTrial.machine w e b
  let x:=RSABlinderTrial.input w n u
  have prep : (RSARevealRetryMachine.setup w T).M.run x=PMF.pure (encodeTuple (List.replicate T x)) := by
    dsimp only [x,RSABlinderTrial.input];rw [RSARevealRetryMachine.setup,route_run _ _ _ (by simp)]
    simp [eval,x,RSABlinderTrial.input]
  have bat:=RevocationTree.Batch.run_machine M (RSARevealRetryMachine.finish w T) (RSARevealRetryMachine.limit M w)
    (List.replicate T x) [] (by unfold RSARevealRetryMachine.limit;omega) (by
      intro y hy;have e : y=x := List.eq_of_mem_replicate (by simpa using hy);subst y
      simp [x,RSABlinderTrial.input,encodeTuple_cons,encodeTuple_nil,RSARevealRetryMachine.limit];omega)
  simp only [List.length_replicate,List.length_nil,List.append_nil,List.nil_append] at bat
  change r∈(((RSARevealRetryMachine.setup w T).M.andThenLin _).run x).support at hr
  rw [Machine.run_andThenLin,prep,PMF.pure_bind,bat,PMF.mem_support_bind_iff] at hr
  obtain ⟨rs,hrs,hr⟩:=hr
  have each:=supportCalls M (List.replicate T x) (valid w n) (by
    intro y hy z hz;have eq : y=x := List.eq_of_mem_replicate hy;rw [eq] at hz
    rw [show M.run x=(uniformWord w).map (RSABlinderTrial.result e b n u) from RSABlinderTrial.law _ _ _ _ _ hn hw hu hb] at hz
    obtain ⟨a,ha,rfl⟩:=(PMF.mem_support_map_iff ..).mp hz
    by_cases good : val a<n ∧ 0<u*(val a)^e%n ∧ u*(val a)^e%n≤b
    · exact Or.inr (by simpa [RSABlinderTrial.result,good] using And.intro (BitString.length_of_mem_support_uniformList ha) good.1)
    · exact Or.inl (by simp [RSABlinderTrial.result,good])) rs hrs
  rw [List.length_replicate] at each
  have width : ∀ a∈rs,a.length≤w := by
    intro a ha;rcases each.2 a ha with rfl|ok <;> simp [*]
  have l:=Glue.length_encodeTuple_le rs w width
  rw [RSARevealRetryMachine.finish,run_pM _ (RSARevealRetryMachine.flags ..).1 (RSARevealRetryMachine.flags ..).2 _ _
    (by simpa [each.1] using l),←each.1,RSARevealRetryMachine.scan_run _ _ _ (by simp [inputStore])
    (by simp [inputStore]) (by simp [inputStore]) width,PMF.mem_support_pure_iff] at hr
  subst r
  have h : ∀ ls : List W,(∀ a∈ls,valid w n a) → valid w n (RSARevealRetryMachine.first ls) := by
    intro ls;induction ls with
    | nil => exact fun _ => Or.inl rfl
    | cons a ls ih => intro hv;rw [RSARevealRetryMachine.first];split
                      · exact ih (fun v h => hv v (.tail _ h))
                      · exact hv a (.head _)
  exact h rs each.2

def prep (w : ℕ) (ms : List Bool) := tuple (ms.map (RSARevealTableMachine.arg w)++[.reg 0,.reg 1])
noncomputable def machine (A : Machine 1) (w e b T : ℕ) (ms : List Bool) :=
  let M:=RSARevealRetryMachine.machine w e b T
  let F:=M.time+4*w+2
  (route [w,w] (prep w ms)).M.andThenLin (RevocationTree.Batch.machine M
    (RSARevealTimeoutDriver.gate w ms.length (RSARevealAccepted.machine A w e ms)) F ms.length 2)
noncomputable def experiment (A : Machine 1) (w e b T n y : ℕ) (ms : List Bool) :=
  let args:=ms.map (RSARevealTableMachine.argWord w n y)
  (RevocationTree.Batch.allCalls (RSARevealRetryMachine.machine w e b T) args).bind fun rs =>
    if []∈rs then PMF.pure [] else
      let zs:=rs.map val
      let pub:=encodeTuple ((RSARevealAccepted.flags ms).map (RSARevealAccepted.image w e n y zs))
      let rows:=RSARevealAccepted.replies w zs ms
      (A.runWith (fun q (_ : Unit) => PMF.pure (RSARevealRuntime.get q.2 0 rows,())) pub ()).map
        (fun z => SigabaNeo.Inline.pairOut z.1 (RSARevealRuntime.state pub rows))
theorem execution (A : Machine 1) (w e b T n y : ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^w) (hy : y<n) (hb : b<n) :
    (machine A w e b T ms).run (RSABlinderTrial.input w n y)=experiment A w e b T n y ms := by
  let M:=RSARevealRetryMachine.machine w e b T
  let args:=ms.map (RSARevealTableMachine.argWord w n y)
  let tail:=[toBits w n,toBits w y]
  have lay : (route [w,w] (prep w ms)).M.run (RSABlinderTrial.input w n y)=PMF.pure (encodeTuple (args++tail)) := by
    unfold RSABlinderTrial.input;rw [route_run _ _ _ (by simp)]
    have same:=RSARevealTableMachine.prepare w n y ms
    unfold RSABlinderTrial.input at same
    rw [route_run _ _ _ (by simp)] at same
    simp only [RSARevealTableMachine.prep,eval_tuple] at same
    have eq:=encodeTuple_injective (by simpa using congrArg PMF.support same)
    simp [prep,eval_tuple,eq,tail,eval,args]
  have bat:=RevocationTree.Batch.run_machine M (RSARevealTimeoutDriver.gate w ms.length (RSARevealAccepted.machine A w e ms))
    (M.time+4*w+2) args tail (by omega) (by
      intro v hv;rcases List.mem_append.mp hv with h|h
      · obtain ⟨m,_,rfl⟩:=List.mem_map.mp h
        simp [RSARevealTableMachine.argWord,RSABlinderTrial.input,encodeTuple_cons,encodeTuple_nil];omega
      · simp [tail] at h;rcases h with rfl|rfl <;> simp <;> omega)
  simp only [args,List.length_map,tail,List.length_cons,List.length_nil] at bat
  rw [machine,Machine.run_andThenLin,lay,PMF.pure_bind,bat,experiment]
  apply Probability.PMF.bind_congr_on_support;intro rs hrs
  obtain ⟨len,ok⟩:=supportCalls M args (valid w n) (by
    intro x hx;obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hx
    exact accepted w e b T n _ hn hw (by cases m <;> simp <;> omega) hb) rs hrs
  rw [show args.length=ms.length by simp [args]] at len
  have gate:=RSARevealTimeoutDriver.gateLaw w (RSARevealAccepted.machine A w e ms) (toBits w n) (toBits w y) rs
    (length_toBits ..) (length_toBits ..) (fun v hv => (ok v hv).imp_right And.left)
  rw [len] at gate
  rw [show tail++rs=toBits w n::toBits w y::rs from rfl,gate]
  split
  · rfl
  next good =>
    have valid' (v : W) (hv : v∈rs) := (ok v hv).resolve_left (fun eq => good (eq ▸ hv))
    have restore : (rs.map val).map (toBits w)=rs := by
      rw [List.map_map];conv_rhs => rw [←List.map_id rs]
      apply List.map_congr_left;intro v hv;change toBits w (val v)=v
      rw [←(valid' v hv).1,toBits_val]
    have law:=RSARevealAccepted.execution A w e n y (rs.map val) ms hn hw hy (by simpa using len)
      (by intro z hz;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz;exact (valid' v hv).2)
    simpa only [RSARevealAccepted.inputs,restore] using law
end Foundations.RSARevealSampledDriver
