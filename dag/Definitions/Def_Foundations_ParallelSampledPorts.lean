import Definitions.Def_Foundations_ParallelPortRounds

/-! Compile a one-port adaptive caller to the three-port PMAC cache interface.
The boot port samples one multiplier before control reaches the source machine. -/
namespace Foundations.ParallelSampledPorts
open SigabaNeo Tape Tape.Prog Cslib Turing MRoutine ElGamalM EtMR CSM.QueryPhase ParallelPortTape ParallelPortRounds
open FeistelHybridRounds (oracle)
noncomputable def service (M : Machine) (T n t d L : ℕ) : H M :=
  let B := space M T n t d
  chain (fwdF (takePhase (Op:=Fin 3) T (eT M)) (takeTime T))
    (chain (loc M (beginP n) B) (rounds M d t n B L))
def reply (n d : ℕ) (f : Fin 3 → W → W) (code : W → W) (k : W) : ℕ → W → W → W
  | 0,_,a => (f 0 a).take n
  | j+1,r,a => if r=[] then (f 0 a).take n else
      reply n d f code k j (r.drop d) (OTP.xorWord a ((f 1 (code (r.take d++k))).take n))
theorem width (n d : ℕ) (f : Fin 3 → W → W) (code : W → W) (k : W) (L : ℕ) (r a : W) :
    (reply n d f code k L r a).length≤n := by
  induction L generalizing r a with
  | zero => exact List.length_take_le ..
  | succ j ih => rw [reply];split <;> first | apply List.length_take_le | apply ih

theorem playback (n d : ℕ) (f : Fin 3 → W → W) (code : W → W) (st : W) (j : ℕ) (r a : W) :
    ProbOracleComp.runWith (oracle f) (result code d n st j r a) () =
      PMF.pure (reply n d f code st.tail j r a,()) := by
  induction j generalizing r a with
  | zero => simp [result,reply,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,oracle]
  | succ j ih =>
    by_cases hr : r=[] <;> simp [result,reply,hr,ProbOracleComp.runWith_map,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query,oracle,ih]

noncomputable def boot (M : Machine) (t : ℕ) (x : W) : H M :=
  fwdF (view 3 M (fetchP t x)) (tF t x)

theorem bootLaw (M : Machine) (t : ℕ) (x q : W) (k : Option W) (ok : InvK t k)
    (f : Fin 3 → W → W) :
    Relay.FwdRuns (oracle f) (boot M t x) (Inline.layout q [] (encS k))
      (fun u => (oj1 t x k u).map fun z => (Inline.layout q z.1 (encS z.2.1),z.2.2)) := by
  simp only [layout_G]
  let s := G M q (lv [] (encS k))
  have h := (srunsView M (fetchP t x) (wf_fetchP t x) (ℓF t x)).lift (ops':=3)
  have fit : Fits (fun i => s (eW M i)) (ℓF t x) := by
    have hk := length_encS_le ok
    simp only [s,G_comp];exact fits_lv (by simp) (show (encS k).length≤x.length+t+2 by omega)
  let c : FeistelHybridRounds.Comp (Store (nT M)) := ProbOracleComp.sample ((embedF (eW M) s) <$> Prog.denote (fetchP t x) (fun i => s (eW M i)))
  have sr : SRuns (boot M t x).machine (boot M t x).time (fun v => v=s) (fun _ => c) := by
    rintro _ rfl;exact h _ fit
  have run := fwdRuns_of_sruns (oracle f) _ _ sr s rfl
  have eta (u : H M) : fwdF u.machine u.time=u := by cases u;unfold fwdF;congr <;> apply Subsingleton.elim
  rw [eta] at run
  convert run using 1 <;> try rfl
  funext u
  rw [show ProbOracleComp.runWith (oracle f) c u =
      ProbOracleComp.runWith (ParallelRuntimeVector.host id) (ProbOracleComp.sample
      ((embedF (eW M) s) <$> Prog.denote (fetchP t x) (fun i => s (eW M i)))) u from by simp [c,ProbOracleComp.runWith_sample]]
  exact (law_fetch M t x (ParallelRuntimeVector.host id) q k ok u).symm

theorem serviceLaw (M : Machine) (T n t d L : ℕ) (code : W → W)
    (eval : ∀ x : W,x.length≤d+t → M.run x=PMF.pure (code x))
    (f : Fin 3 → W → W) (q st : W) (hq : q.length≤T) (hs : st.length≤t+1) (ht : st.tail.length≤t) :
    Relay.FwdRuns (oracle f) (service M T n t d L) (Inline.layout q [] st)
      (fun u => PMF.pure (Inline.layout q (reply n d f code st.tail L q (List.replicate n false)) st,u)) := by
  let B := space M T n t d
  let z := List.replicate n false
  let s := G M q (lv [] st)
  let c := (fun y => G M q (lv y st)) <$> result code d n st L q z
  have sr : SRuns (service M T n t d L).machine (service M T n t d L).time (fun v => v=s) (fun _ => c) := by
    rintro _ rfl
    have take := at_take 3 M T q st
    rw [List.take_of_length_le (by omega : q.length≤T+1)] at take
    apply thenPure take
    have fit : Fits (V st q []) (fun _ => B) := by
      intro i;simp [V,lv,B,space,Function.update_apply];split_ifs <;> (try simp_all) <;> omega
    have pre := at_view 3 M (beginP n) (loopFree_putW ..) (coinFree_putW ..) B q _ fit
    have upd : (beginP n).run (V st q [])=V st q z := by
      rw [beginP,run_putW];funext i;simp [V,lv,z,Function.update_apply];split_ifs <;> simp_all
    rw [upd] at pre
    apply thenPure pre
    exact runAt M code T n t d eval L q st q z hs ht hq (by simp [z])
  have run := fwdRuns_of_sruns (oracle f) _ _ sr s rfl
  simp only [layout_G]
  have eta (u : H M) : fwdF u.machine u.time=u := by cases u;unfold fwdF;congr <;> apply Subsingleton.elim
  rw [eta] at run
  convert run using 1 <;> try rfl
  funext u;cases u
  simp [c,ProbOracleComp.runWith_map,playback,z]

noncomputable def ports (M : Machine) (T n t d L : ℕ) (x : W) (i : Fin 2) : H M :=
  if i=0 then service M T n t d L else boot M t x
noncomputable def clock (M : Machine) (T n t d L : ℕ) (x : W) :=
  Finset.univ.sup fun i => (ports M T n t d L x i).time
noncomputable def machine (w p t n L : ℕ) (A : Machine 1) (x : W) : Machine 3 :=
  let V := Fetch.fetch A
  let M := ParallelLiveOffset.machine w p (2*w+t)
  InlineFwd.fwdMachine (ports M V.time n t (2*w) L x) V [] (clock M V.time n t (2*w) L x) (n+x.length)
def answer (w p n L : ℕ) (f : Fin 3 → W → W) (k q : W) :=
  reply n (2*w) f (ParallelLiveOffset.code w p) k L q (List.replicate n false)
noncomputable def joint (w p t n L : ℕ) (x : W) (f : Fin 3 → W → W)
    (q : Fin 2 × W) (s : Option W × Unit) :=
  if q.1=0 then PMF.pure (answer w p n L f (encS s.1).tail q.2,s) else oj1 t x s.1 s.2
theorem run (w p t n L : ℕ) (A : Machine 1) (x input : W) (f : Fin 3 → W → W) :
    (machine w p t n L A x).runWith (oracle f) input ()= (uniformWord t).bind
      fun k => A.runWith (ParallelRuntimeVector.host (answer w p n L f k)) x () := by
  let D := Fetch.fetch A
  let T := D.time
  let M := ParallelLiveOffset.machine w p (2*w+t)
  let J := joint w p t n L x f
  have rep (o : Fin 2) (q : W) (k : Option W) (hq : q.length≤T) (ok : InvK t k) :
      Relay.FwdRuns (oracle f) (ports M T n t (2*w) L x o) (Inline.layout q [] (encS k))
        (fun u => (J (o,q) (k,u)).map fun y => (Inline.layout q y.1 (encS y.2.1),y.2.2)) := by
    fin_cases o
    · have ht : (encS k).tail.length≤t := by cases k with
                                              | none => simp [encS]
                                              | some k => simp [encS,ok k rfl]
      simpa [ports,J,joint,answer] using serviceLaw M T n t (2*w) L (ParallelLiveOffset.code w p)
        (ParallelLiveOffset.eval w p (2*w+t)) f q (encS k) hq (length_encS_le ok) ht
    · simpa (config:={decide:=true}) [ports,J,joint] using bootLaw M t x q k ok f
  have stable (o : Fin 2) (q : W) (k : Option W) (u : Unit) (_ : q.length≤T) (ok : InvK t k)
      (z : W × Option W × Unit) (hz : z∈(J (o,q) (k,u)).support) : InvK t z.2.1 ∧ z.1.length≤n+x.length := by
    fin_cases o
    · change z∈(PMF.pure (answer w p n L f (encS k).tail q,k,u)).support at hz
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
      exact ⟨ok,(width ..).trans (Nat.le_add_right ..)⟩
    · change z∈(oj1 t x k u).support at hz
      cases k with
      | none =>
        obtain ⟨v,hv,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
        exact ⟨fun v' eq => by cases eq;exact BitString.length_of_mem_support_uniformList hv,by simp⟩
      | some k =>
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
        exact ⟨ok,by simp⟩
  have h := InlineFwd.runWith_fwdMachine (ports M T n t (2*w) L x) D [] (clock M T n t (2*w) L x) (n+x.length)
    (oracle f) encS (InvK t) J (fun o => Finset.le_sup (f:=fun i => (ports M T n t (2*w) L x i).time) (Finset.mem_univ o))
    rep stable none (fun _ h => by cases h) rfl input ()
  refine h.trans ?_
  rw [show D=Fetch.fetch A from rfl,Fetch.runWith_fetch]
  have first : J (1,[]) (none,())=(uniformWord t).bind fun k => PMF.pure (x,some k,()) := rfl
  rw [first,PMF.bind_bind,PMF.map_bind]
  apply congrArg (PMF.bind _);funext k
  rw [PMF.pure_bind]
  let O' := fun q : Fin 1 × W => J (q.1.castSucc,q.2)
  let embed := fun u : Unit => (some k,u)
  have coupled := Relay.runWith_stateMap (ParallelRuntimeVector.host (answer w p n L f k)) O' embed (by
    intro q u
    have zero : q.1.castSucc=(0:Fin 2) := by have eq : q.1=0 := Subsingleton.elim ..;rw [eq];rfl
    simp [O',J,joint,zero,ParallelRuntimeVector.host,embed,encS]) (A.machine.runOracle A.time x) ()
  change ((A.runWith O' x (embed ())).map _)=_
  unfold Machine.runWith
  rw [coupled,PMF.map_comp]
  exact PMF.map_id _
noncomputable def factor (w p t n L T : ℕ) (x : W) :=
  let M := ParallelLiveOffset.machine w p (2*w+t)
  InlineFwd.fwdFactor0 (ports M T n t (2*w) L x) (clock M T n t (2*w) L x) (n+x.length) 0*InlineFwd.wsFactor 0
theorem cost (w p t n L : ℕ) (A : Machine 1) (x : W) :
    (machine w p t n L A x).cost ≤ factor w p t n L (Fetch.fetch A).time x*(111*A.cost) :=
  (InlineFwd.cost_fwdMachine_le _ ..).trans (Nat.mul_le_mul_left _ (Fetch.cost_fetch_le A))
open PrefixCBCExpansion HashIndexedXor
open SigabaNeo.Lattices.Algo (val)
theorem canonical {p L n : ℕ} [NeZero p] (w : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (idx : Fin L ↪ ZMod p) (k : W) (f : Block w → Block n) (g : Block n → Block n)
    (q : ParallelMACGame.Msg p L) :
    let raw := (positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)
    let v := fun y => PRF.funWord (f (PRF.wordFun w y))
    answer w p n L (ParallelOuterCache.ports n g v) k raw =
      PRF.funWord (g (ParallelMACGame.hash (f ∘ ParallelMessageTag.address w idx (val k : ZMod p)) q)) := by
  classical
  intro raw v
  let pkt := ParallelRuntimeTag.packet w idx
  let field := f ∘ ParallelMessageTag.address w idx (val k : ZMod p)
  let host := ParallelOuterCache.ports n g v
  have wd (z) : (pkt z).length=2*w := by simp [pkt,ParallelRuntimeTag.packet,ParallelOffsetRelay.word,Lattices.Algo.length_toBits,two_mul]
  have point (z : Fin L × ZMod p) : v (ParallelLiveOffset.code w p (pkt z++k))=PRF.funWord (field z) := by
    let word := ParallelOffsetRelay.word (p:=p) w
    have size : p<2^w := by have := NeZero.pos p;omega
    have hi : val (word (idx z.1))=(idx z.1).val := ModArith.toBits_lt_val ((idx z.1).val_lt.trans size)
    have hx : val (word z.2)=z.2.val := ModArith.toBits_lt_val (z.2.val_lt.trans size)
    have live := ParallelLiveOffset.canonical w p (word (idx z.1)) (word z.2) k
      (Lattices.Algo.length_toBits ..) (Lattices.Algo.length_toBits ..) hw room size
      (hi.trans_lt (idx z.1).val_lt) (hx.trans_lt z.2.val_lt)
    have value : (ParallelMaskPrime.offset idx (val k:ZMod p) z).val=(z.2.val+(idx z.1).val*val k)%p := by
      simp only [ParallelMaskPrime.offset,ZMod.val_add,ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod,Nat.add_mod_mod]
    change PRF.funWord (f (PRF.wordFun w (ParallelLiveOffset.code w p ((word (idx z.1)++word z.2)++k))))=_
    rw [live,hi,hx]
    simp [field,ParallelMessageTag.address,ParallelOffsetRelay.word,value]
  have fold (xs : List (Fin L × ZMod p)) (j : ℕ) (a : Block n) (cap : xs.length≤j) :
      reply n (2*w) host (ParallelLiveOffset.code w p) k j (xs.flatMap pkt) (PRF.funWord a)=
        PRF.funWord (g (a+(xs.map field).sum)) := by
    induction xs generalizing j a with
    | nil => cases j <;> simp [reply,host,ParallelOuterCache.ports,PRF.wordFun_funWord,PRF.funWord_length]
    | cons z xs ih =>
      cases j with
      | zero => simp at cap
      | succ j =>
        have ne : pkt z++xs.flatMap pkt≠[] := by
          intro h;have h' := congrArg List.length h;simp [wd] at h';omega
        rw [List.flatMap_cons,reply,if_neg ne,List.take_left' (wd z),List.drop_left' (wd z)]
        change reply _ _ _ _ _ _ _ (OTP.xorWord _ ((v _).take n))=_
        rw [point,List.take_of_length_le (PRF.funWord_length _).le,IndexedParityTape.xor,ih _ _ (by simpa using cap)]
        simp [add_assoc]
  have zero : PRF.funWord (0 : Block n)=List.replicate n false := by
    apply List.ext_getElem <;> simp [PRF.funWord] <;> intros <;> rfl
  unfold answer
  rw [←zero]
  simpa [ParallelMACGame.hash,sumHom,raw,field,pkt,host] using fold (positions q).toList L 0
    (by simpa using position_count q)

theorem cached (w p t n L : ℕ) (A : Machine 1) (x input : W) (v : W → W)
    (hv : ∀ y,(v y).length≤n) :
    let B := machine w p t n L A x
    ((ParallelOuterCache.machine n B).runWith (FeistelCacheTables.host v) input ()).map Prod.fst =
      (Probability.PMF.uniformOfFintype (Block n → Block n)).bind fun g =>
        (uniformWord t).bind fun k => (A.runWith (ParallelRuntimeVector.host
          (answer w p n L (ParallelOuterCache.ports n g v) k)) x ()).map Prod.fst := by
  intro B
  rw [ParallelOuterCache.run n v hv]
  simp only [B,run,PMF.map_bind]
end Foundations.ParallelSampledPorts
