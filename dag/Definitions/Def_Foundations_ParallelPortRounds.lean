import Definitions.Def_Foundations_ParallelPortTape

/-! Bounded native rounds for the cache caller. Inner calls use port one and
the final XOR uses port zero, on the same host channel state. -/
namespace Foundations.ParallelPortRounds
open SigabaNeo Tape Tape.Prog Cslib Turing MRoutine ElGamalM EtMR CSM.QueryPhase ParallelPortTape
open FeistelHybridRounds (Comp)
abbrev H (M : Machine) := Relay.FwdRoutine (nT M) 3
noncomputable def loc (M : Machine) (p : Prog 42) (B : ℕ) : H M :=
  fwdF (view 3 M p) (p.timeBoundT (fun _ => B))
noncomputable def call (M : Machine) : H M := fwdF (work 3 M M le_rfl) (machTime M)
noncomputable def query (M : Machine) (j : Fin 3) (n D : ℕ) : H M :=
  fwdF (queryPhase j (eQ M)) (queryTime D n)
noncomputable def chain {M : Machine} (a b : H M) : H M := fwdF (a.machine.seq b.machine) (a.time+b.time)
noncomputable def branch {M : Machine} (a b : H M) : H M :=
  fwdF (MultiTapePTM.branch (eW M 39) a.machine b.machine) (max a.time b.time+1)
def space (M : Machine) (T n t d : ℕ) := 4*(T+n+t+d+M.time+3)
noncomputable def finalH (M : Machine) (B n : ℕ) : H M :=
  chain (loc M (frame 1 n n) B) (chain (query M 0 n n) (loc M deliver B))
noncomputable def body (M : Machine) (d t n B : ℕ) (rest : H M) : H M :=
  chain (loc M (pre d t) B) (chain (call M) (chain (loc M (frame 41 M.time n) B)
    (chain (query M 1 n M.time) (chain (loc M add B) rest))))
noncomputable def rounds (M : Machine) (d t n B : ℕ) : ℕ → H M
  | 0 => finalH M B n
  | j+1 => branch (body M d t n B (rounds M d t n B j)) (finalH M B n)

private theorem det (M : Machine) (q y : W) (v : Store 42) (empty : v 41=[])
    (ev : M.run (v 40)=PMF.pure y) :
    At (call M).machine (call M).time (G M q v) (pure (G M q (Function.update v 41 y))) := by
  let z := G M q v
  let d := PKE.HybridRelay.drawLocal M (v 40)
  let f := fun r => G M q (Function.update v 41 r)
  have h : SRuns (call M).machine (call M).time (fun x => x=z)
      (fun _ => f <$> ProbOracleComp.sample d) := by rintro _ rfl;exact at_work 3 M M le_rfl q v empty
  apply GGMRoutine.sruns_congr h (F':=fun _ => pure (f y)) _ z rfl
  intro _ _ σ O u
  simp only [ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_pure]
  change ((M.run (v 40)).map _).map _=_
  rw [ev,PMF.pure_map,PMF.pure_map]
  rfl

private theorem replyThen (M : Machine) (j : Fin 3) (n D : ℕ) (q w : W) (v : Store 42)
    (hi : v 36=MultiTapeTM.frame w++List.replicate n true) (hw : w.length≤D)
    (ho : v 37=[]) (hm : v 35=[]) (rest : H M) (c : W → Comp (Store (nT M)))
    (hc : ∀ u,u.length≤n → At rest.machine rest.time (G M q (Function.update v 37 u)) (c u)) :
    At (chain (query M j n D) rest).machine (chain (query M j n D) rest).time (G M q v)
      (ProbOracleComp.query (j,w) >>= fun u => c (u.take n)) := by
  let f := fun u : W => G M q (Function.update v 37 (u.take n))
  let g := fun s : Store (nT M) => c (s (eW M 37))
  have h := thenReply j w f g (at_query M j n D q w v hi hw ho hm) (fun u => by
    simpa only [chain,query,fwdF,f,g,G_eW,Function.update_self] using hc (u.take n) (List.length_take_le ..))
  simpa only [chain,query,fwdF,f,g,G_eW,Function.update_self] using h

def result (code : W → W) (d n : ℕ) (st : W) : ℕ → W → W → Comp W
  | 0,_,a => (fun z : W => z.take n) <$> ProbOracleComp.query (0,a)
  | j+1,r,a => if r=[] then (fun z : W => z.take n) <$> ProbOracleComp.query (0,a)
    else ProbOracleComp.query (1,code (r.take d++st.tail)) >>= fun y =>
      result code d n st j (r.drop d) (OTP.xorWord a (y.take n))

private theorem finishAt (M : Machine) (T n t d : ℕ) (q st r a : W)
    (hs : st.length≤t+1) (hr : r.length≤T) (ha : a.length≤n) :
    let B := space M T n t d
    At (finalH M B n).machine (finalH M B n).time (G M q (V st r a))
      ((fun y : W => G M q (lv (y.take n) st)) <$> ProbOracleComp.query (0,a)) := by
  intro B
  have fit : Fits (V st r a) (fun _ => B) := by intro i;simp [V,lv,B,space,Function.update_apply];split_ifs <;> (try simp_all) <;> omega
  have h := at_view 3 M _ (frameFlags 1 n n).1 (frameFlags 1 n n).2 B q _ fit
  rw [last n st r a ha] at h
  apply thenPure h
  rw [←bind_pure_comp]
  apply replyThen M 0 n n q a _ rfl ha rfl rfl (loc M deliver B) (fun u => pure (G M q (lv u st)))
  intro u hu
  have ff : Fits (Function.update (finalView n st r a) 37 u) (fun _ => B) := by
    intro i;simp [finalView,V,lv,Function.update_apply,B,space];split_ifs <;> (try simp_all [Prog.length_frame]) <;> omega
  simpa only [loc,fwdF,done] using at_view 3 M deliver (show deliver.LoopFree from ⟨trivial,lf_keepP ..⟩)
    (cf_seq2 rfl (cf_keepP ..)) B q _ ff

theorem runAt (M : Machine) (code : W → W) (T n t d : ℕ)
    (eval : ∀ x : W,x.length≤d+t → M.run x=PMF.pure (code x))
    (j : ℕ) (q st r a : W) (hs : st.length≤t+1) (ht : st.tail.length≤t)
    (hr : r.length≤T) (ha : a.length≤n) :
    let B := space M T n t d
    At (rounds M d t n B j).machine (rounds M d t n B j).time (G M q (V st r a))
      ((fun y => G M q (lv y st)) <$> result code d n st j r a) := by
  intro B
  induction j generalizing r a with
  | zero => simpa only [rounds,B,result,Functor.map_map,Function.comp_def] using finishAt M T n t d q st r a hs hr ha
  | succ j ih =>
    have endLaw := finishAt M T n t d q st r a hs hr ha
    by_cases empty : r=[]
    · apply MultiTapePTM.RunsWords.branch_nil _ _ (by simp [V,empty])
      apply MultiTapePTM.RunsWords.mono (time := (finalH M B n).time) _ (Nat.le_max_right ..)
      simpa only [result,if_pos empty,Functor.map_map,Function.comp_def] using endLaw
    · apply MultiTapePTM.RunsWords.branch_ne_nil _ _ (by simpa [V] using empty)
      apply MultiTapePTM.RunsWords.mono (time := (body M d t n B (rounds M d t n B j)).time) _ (Nat.le_max_left ..)
      let x := r.take d++st.tail
      let tail := r.drop d
      let y := code x
      have bound : x.length≤d+t := by simp only [x,List.length_append];exact Nat.add_le_add (List.length_take_le ..) ht
      have out : y.length≤M.time := MLoop.length_le_time_of_mem_run M x y (by rw [eval x bound];simp [y])
      have tr : tail.length≤T := by dsimp [tail];simp;omega
      have fit : Fits (V st r a) (fun _ => B) := by intro i;simp [V,lv,B,space,Function.update_apply];split_ifs <;> (try simp_all) <;> omega
      have h := at_view 3 M _ (preFlags d t).1 (preFlags d t).2 B q _ fit
      rw [unpack d t st r a ht] at h
      apply thenPure h
      apply thenPure (det M q y (P st tail a x) rfl (eval x bound))
      have fit' : Fits (inView st tail a x y) (fun _ => B) := by
        intro i;simp [inView,P,V,lv,Function.update_apply,B,space];split_ifs <;> (try simp_all) <;> omega
      have h' := at_view 3 M _ (frameFlags 41 M.time n).1 (frameFlags 41 M.time n).2 B q _ fit'
      rw [ask M.time n st tail a x y out] at h'
      apply thenPure h'
      simp only [result,if_neg empty,map_bind]
      let c := fun u : W => (fun z => G M q (lv z st)) <$> result code d n st j tail (OTP.xorWord a u)
      apply replyThen M 1 n M.time q y _ rfl out rfl rfl _ c
      intro u hu
      have fit'' : Fits (Function.update (req n st tail a x y) 37 u) (fun _ => B) := by
        intro i;simp [req,P,V,lv,B,space,Function.update_apply];split_ifs <;> (try simp_all [Prog.length_frame]) <;> omega
      have next := at_view 3 M add (show add.LoopFree from ⟨trivial,lf_keepP ..⟩) (cf_seq2 rfl (cf_keepP ..)) B q _ fit''
      rw [save] at next
      apply thenPure next
      exact ih tail _ tr ((OTP.length_xorWord ..).le.trans ha)
end Foundations.ParallelPortRounds
