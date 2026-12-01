import Definitions.Def_Foundations_RSARevealTrialLaw
import Definitions.Def_Foundations_RevocationTreeBatch
import Definitions.Def_Foundations_Impl_RSAHashStages

/-! # A single clocked machine for bounded interactive RSA rejection sampling
The tape holds copies of the public modulus and multiplier. A re-entrant loop
runs the blinding trial on each copy; the terminal tape scan returns the first
accepted word. An empty word denotes timeout. -/
namespace Foundations.RSARevealRetryMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open RSAHashWires RSAHashStages GGMHM ElGamalM
abbrev W := List Bool
def first : List W → W
  | [] => []
  | r::rs => if r=[] then first rs else r

def scan (w : ℕ) : ℕ → Prog 42
  | 0 => .nop 41
  | T+1 => .ifBit 0 (rdN 41 0 39 (w+1)) (.prim (.tail 0) ⨾ scan w T)

theorem flags (w : ℕ) : ∀ T,(scan w T).LoopFree ∧ (scan w T).CoinFree
  | 0 => ⟨trivial,rfl⟩
  | T+1 => ⟨⟨lf_rdN ..,trivial,(flags w T).1⟩,Bool.and_eq_true_iff.mpr
      ⟨cf_rdN ..,Bool.and_eq_true_iff.mpr ⟨rfl,(flags w T).2⟩⟩⟩

theorem scan_run (w : ℕ) (rs : List W) (s : Store 42) (hx : s 0=encodeTuple rs)
    (clean : s 39=[]) (blank : s 41=[]) (len : ∀ r∈rs,r.length≤w) :
    run (scan w rs.length) s 41=first rs := by
  induction rs generalizing s with
  | nil => simpa [scan,first,run_nop] using blank
  | cons r rs ih =>
    cases r with
    | nil =>
      simp only [List.length_cons,scan,run_ifBit,hx,encodeTuple_cons,first,if_true]
      change run (.prim (.tail 0) ⨾ scan w rs.length) s 41=_
      rw [run_seq];apply ih
      · simp [run_prim,Prim.apply,hx,encodeTuple_cons,MultiTapeTM.frame]
      · simpa [run_prim,Prim.apply] using clean
      · simpa [run_prim,Prim.apply] using blank
      · exact fun a ha => len a (.tail _ ha)
    | cons b r =>
      have lim:=len (b::r) (.head _)
      change run (scan w (rs.length+1)) s 41=_
      rw [scan,run_ifBit,if_pos (by simp [hx,encodeTuple_cons,Prog.frame_cons,hd])]
      rw [run_rdN (by decide) (by decide) (by decide) (b::r) (encodeTuple rs) _ _ hx clean (by omega)]
      simp [blank,first]

def limit (M : Machine) (w : ℕ) := M.time+4*w+2
noncomputable def finish (w T : ℕ) := pM (scan w T) (T*(2*w+1))
noncomputable def setup (w T : ℕ) := route [w,w] (tuple (List.replicate T .input))
noncomputable def machine (w e b T : ℕ) :=
  let M:=RSABlinderTrial.machine w e b
  (setup w T).M.andThenLin (RevocationTree.Batch.machine M (finish w T) (limit M w) T 0)

def decode (r : W) : Option ℕ := if r=[] then none else some (SigabaNeo.Lattices.Algo.val r)

theorem first_law (M : Machine) (x : W) : ∀ T,
    (RevocationTree.Batch.allCalls M (List.replicate T x)).map (decode ∘ first)=
      RSARevealTrialLaw.trials M x T
  | 0 => by simp [RevocationTree.Batch.allCalls,first,decode,RSARevealTrialLaw.trials,PMF.pure_map]
  | T+1 => by
    rw [List.replicate_succ,RevocationTree.Batch.allCalls,PMF.map_bind,RSARevealTrialLaw.trials]
    congr 1;funext r
    by_cases h : r=[]
    · subst r;simpa [PMF.map_comp,Function.comp_def,first] using first_law M x T
    · simp [h,PMF.map_comp,Function.comp_def,first,decode];exact PMF.map_const ..

theorem run (w e b T n u : ℕ) (hn : 1<n) (hw : n<2^w) (hu : u<n) (hb : b<n) :
    ((machine w e b T).run (RSABlinderTrial.input w n u)).map decode=
      RSARevealTrialLaw.trials (RSABlinderTrial.machine w e b) (RSABlinderTrial.input w n u) T := by
  let M:=RSABlinderTrial.machine w e b
  let x:=RSABlinderTrial.input w n u
  have prep : (setup w T).M.run x=PMF.pure (encodeTuple (List.replicate T x)) := by
    dsimp only [x,RSABlinderTrial.input]
    rw [setup,route_run _ _ _ (by simp : [SigabaNeo.Lattices.Algo.toBits w n,SigabaNeo.Lattices.Algo.toBits w u].map List.length=[w,w])]
    simp [eval,x,RSABlinderTrial.input]
  have cap : ∀ y∈List.replicate T x++[],y.length≤limit M w := by
    intro y hy;have eq : y=x := (List.eq_of_mem_replicate (by simpa using hy));subst y
    simp [x,RSABlinderTrial.input,encodeTuple_cons,encodeTuple_nil,limit];omega
  have bat:=RevocationTree.Batch.run_machine M (finish w T) (limit M w) (List.replicate T x) [] (by unfold limit;omega) cap
  simp only [List.length_replicate,List.length_nil,List.append_nil,List.nil_append] at bat
  change (((setup w T).M.andThenLin _).run x).map decode=_
  rw [Machine.run_andThenLin,prep,PMF.pure_bind,bat,PMF.map_bind,←first_law,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro rs hrs
  have each : ∀ k (z : List W), z∈(RevocationTree.Batch.allCalls M (List.replicate k x)).support →
      z.length=k ∧ ∀ v∈z,v.length≤w := by
    intro k;induction k with
    | zero => intro z hz;have eq : z=[] := by simpa [RevocationTree.Batch.allCalls] using hz
              simp [eq]
    | succ k ih =>
      intro z hz;rw [List.replicate_succ,RevocationTree.Batch.allCalls,PMF.mem_support_bind_iff] at hz
      obtain ⟨r,hr,hz⟩:=hz
      obtain ⟨zs,hzs,rfl⟩:=(PMF.mem_support_map_iff ..).mp hz
      obtain ⟨lk,wk⟩:=ih zs hzs
      rw [show M.run x=(uniformWord w).map (RSABlinderTrial.result e b n u) from RSABlinderTrial.law _ _ _ _ _ hn hw hu hb] at hr
      obtain ⟨a,ha,rfl⟩:=(PMF.mem_support_map_iff ..).mp hr
      have la:=BitString.length_of_mem_support_uniformList ha
      refine ⟨by simp [lk],?_⟩;intro v hv;rcases List.mem_cons.mp hv with rfl|h
      · simp only [RSABlinderTrial.result];split_ifs <;> simp [la]
      · exact wk _ h
  obtain ⟨len,width⟩:=each T rs hrs
  have l:=Glue.length_encodeTuple_le rs w width
  rw [finish,run_pM _ (flags ..).1 (flags ..).2 _ _ (by simpa [len] using l),←len,
    scan_run _ _ _ (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore]) width,PMF.pure_map];rfl

theorem timeout {n : ℕ} [NeZero n] (l e T : ℕ) (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l))
    (hb : RSARevealRange.bound l<n) (hbound : n≤4*RSARevealRange.bound l) (u : (ZMod n)ˣ)
    (perm : Function.Bijective (RSARevealRange.image e u)) :
    (((machine (2*l) e (RSARevealRange.bound l) T).run
      (RSABlinderTrial.input (2*l) n (u:ZMod n).val)).map decode none).toReal=(3/4:ℝ)^T := by
  rw [run _ _ _ _ _ _ hn hw (u:ZMod n).val_lt hb,RSARevealTrialLaw.timeout l e T hl hn hw hb hbound u perm]
end Foundations.RSARevealRetryMachine
