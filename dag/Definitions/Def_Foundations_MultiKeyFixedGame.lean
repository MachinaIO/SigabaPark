import Definitions.Def_Foundations_MultiKeyFixedIndex

namespace Foundations.MultiKeyFixedGame
set_option maxRecDepth 8192
open SigabaNeo Cslib Cslib.Probability.PMF MultiKeyChallenge MultiKeyAdaptiveTape MultiKeyExchangeTape MultiKeyReplyFormat
open MultiKeyScheduleTape (instructions)

theorem empty_args : decodeArgs 2 [] = none := by
  cases h : decodeArgs 2 [] with
  | none => rfl
  | some xs =>
    have e := EtM.decodeArgs_some h
    cases xs with
    | nil => simp at e
    | cons x xs => simp [SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame] at e

theorem empty_once (p : Cipher.Params) (f : Word → PMF Word) (b used : Bool) :
    once p f b (0,[]) used=PMF.pure ([],used) := by cases used <;> simp [once,pair,empty_args]

theorem empty_local (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) :
    localLaw p I b []=PMF.pure [] := by simp [localLaw,CPACipher.lorPair,empty_args]

theorem observed (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (q : Query) :
    localLaw p I b q.2 = (match pair p q with
      | none => PMF.pure [] | some xy => Cipher.cipherLaw p I (msg b xy)) := by
  rw [localLaw,←MultiKeyProgramHybrid.pair_msg p b q]
  cases pair p q <;> rfl

theorem cipher_len (p : Cipher.Params) (I : Impl Cipher.sig) (m w : Word)
    (hw : w∈(Cipher.cipherLaw p I m).support) : w.length ≤ (I.machine Cipher.Alg.enc).time := by
  obtain ⟨k,_,hw⟩ := (PMF.mem_support_bind_iff ..).mp hw
  exact ElGamalR.length_out1_le I Cipher.Alg.enc _ _ w hw

noncomputable def mark (p : Cipher.Params) (q : Query) (j i : ℕ) (used : Bool) :=
  used || (decide (i=j) && (pair p q).isSome)

theorem query_step (p : Cipher.Params) (I : Impl Cipher.sig) (Q j i n : ℕ) (b used : Bool) (q : Query)
    (hi : i < Q) (hu : i≤j → used=false) :
    joint p I (I.machine Cipher.Alg.enc).time (once p (Cipher.cipherLaw p I) b) q (instructions j i (n+1),used) =
      ((oracle p I Q (cut j b) q i).map fun z => (z.1,instructions j (i+1) n,mark p q j i used)) := by
  obtain ⟨o,w⟩ := q
  obtain rfl : o=0 := Subsingleton.elim ..
  let q : Query := (0,w)
  have idnil (x : Word) : (if x=[] then [] else x)=x := by split <;> simp_all
  have empty := empty_local p I
  have loc (c : Bool) := observed p I c q

  rcases lt_trichotomy i j with h|h|h
  · have hj : i≠j := Nat.ne_of_lt h
    have hbit : decide (cut j b ≤ i)=false := by cases b <;> simp [cut] <;> omega
    simp only [joint,host,left,right,instructions,decide_eq_false hj,decide_eq_false (by omega : ¬ j < i),
      List.headD_cons,List.tail_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false,Bool.not_false,Bool.and_self,
      ite_true,Bool.true_and,Bool.and_false,empty_once,PMF.pure_bind,out,empty,PMF.pure_map,List.take_nil,
      first,ite_eq_left_iff,oracle,if_pos hi,hbit,mark,Bool.or_false]
    rw [loc false]
    cases hp : pair p q <;> simp [q] at hp ⊢ <;> simp [hp,←PMF.bind_pure_comp,Function.comp_def,first,idnil]
  · subst i
    obtain rfl := hu le_rfl
    have hbit : decide (cut j b ≤ j)=b := by cases b <;> simp [cut]
    simp only [joint,host,left,right,instructions,decide_eq_true (rfl : j=j),decide_eq_false (Nat.lt_irrefl j),
      List.headD_cons,List.tail_cons,List.isEmpty_cons,Bool.true_eq,Bool.false_eq_true,ite_false,Bool.not_true,
      ite_true,Bool.and_false,Bool.false_and,once,out,empty,PMF.pure_bind,PMF.pure_map,first,if_pos rfl,
      oracle,if_pos hi,hbit,mark,Bool.false_or,Bool.true_and]
    simp only [decide_true,ite_true,ite_false,Bool.not_true,Bool.false_and,Bool.and_false,Bool.false_eq_true,Bool.true_and,List.tail_cons,empty,PMF.pure_bind,PMF.pure_map]
    cases hp : pair p (0,w) with
    | none => simp [hp]
    | some xy =>
      simp only [hp,PMF.bind_map,Function.comp_def,Option.isSome_some,PMF.map_comp]
      rw [←PMF.bind_pure_comp]
      apply bind_congr_on_support
      intro y hy
      simp [List.take_of_length_le (cipher_len _ _ _ _ hy)]
  · have hj : i≠j := by omega
    have hbit : decide (cut j b ≤ i)=true := by cases b <;> simp [cut] <;> omega
    simp only [joint,host,left,right,instructions,decide_eq_false hj,decide_eq_true h,
      List.headD_cons,List.tail_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false,Bool.not_false,Bool.and_self,
      ite_true,Bool.true_and,Bool.not_true,Bool.and_false,empty_once,PMF.pure_bind,out,empty,PMF.pure_map,List.take_nil,
      first,oracle,if_pos hi,hbit,mark,Bool.or_false]
    rw [loc true]
    cases hp : pair p q <;> simp [q] at hp ⊢ <;> simp [hp,←PMF.bind_pure_comp,Function.comp_def,first,idnil]


theorem simulate {α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (Q j : ℕ) (b : Bool)
    {P : Program α} {k : ℕ} (H : ProbOracleComp.IsQueryBounded P k)
    (i slots : ℕ) (used : Bool) (hslots : k≤slots) (hk : i+k≤Q) (hu : i≤j → used=false) :
    (ProbOracleComp.runWith (joint p I (I.machine Cipher.Alg.enc).time (once p (Cipher.cipherLaw p I) b)) P
      (instructions j i slots,used)).map Prod.fst =
    (ProbOracleComp.runWith (oracle p I Q (cut j b)) P i).map Prod.fst := by
  induction H generalizing i slots used with
  | pure a k => simp
  | liftBind t cont k _ ih =>
    cases t with
    | inl t =>
      change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin t) >>= cont) _).map Prod.fst =
        (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin t) >>= cont) i).map Prod.fst
      rw [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
      exact congrArg _ (funext fun z => ih z i slots used hslots hk hu)
    | inr q =>
      change i+(k+1)≤Q at hk
      change (ProbOracleComp.runWith _ (ProbOracleComp.query (spec:=fun _ : Query => Word) q >>= cont) _).map Prod.fst =
        (ProbOracleComp.runWith _ (ProbOracleComp.query (spec:=fun _ : Query => Word) q >>= cont) i).map Prod.fst
      change k+1≤slots at hslots
      obtain ⟨slots,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : slots≠0)
      have hi : i < Q := by omega
      rw [ProbOracleComp.runWith_bind,PMF.map_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_bind,PMF.map_bind,
        ProbOracleComp.runWith_query,query_step p I Q j i _ b used q hi hu,PMF.bind_map]
      apply bind_congr_on_support
      rintro ⟨w,t⟩ hw
      have eqt : t=i+1 := by
        simp only [oracle,if_pos hi] at hw
        cases h : pair p q with
        | none =>
          have eq : (w,t)=([],i+1) := by simpa [h] using hw
          exact congrArg Prod.snd eq
        | some xy =>
          rw [h,PMF.support_map] at hw
          obtain ⟨_,_,eq⟩ := hw
          exact (congrArg Prod.snd eq).symm
      subst t
      exact ih w (i+1) slots (mark p q j i used) (by omega) (by omega) (fun h => by
        have hne : i≠j := by omega
        simp [mark,hne,hu (by omega)])

theorem ss_output (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine 1) (j Q : ℕ) (b : Bool)
    (hP : ProbOracleComp.IsQueryBounded (A.machine.runOracle A.time (Cipher.paramsWord p)) Q) :
    (Cipher.ssExp p I b (MultiKeyFixedIndex.machine p I (I.machine Cipher.Alg.enc).time j A)).map Prod.fst =
    (game p I Q (cut j b) A).map Prod.fst := by
  let B := MultiKeyFixedIndex.machine p I (I.machine Cipher.Alg.enc).time j A
  change ((uniformWord p.keyLen).bind (fun k => ProbOracleComp.runWith (Cipher.ssOracle p I b k)
    (B.machine.runOracle B.time (Cipher.paramsWord p)) false)).map _ = _
  rw [resample]
  change (B.runWith _ _ false).map _ = _
  dsimp only [B]
  rw [MultiKeyFixedIndex.run,PMF.map_comp]
  have hclock := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (Cipher.paramsWord p)).1
  rcases le_total Q A.time with h | h
  · exact simulate p I Q j b hP 0 A.time false h (by omega) (fun _ => rfl)
  · exact simulate p I Q j b hclock 0 A.time false le_rfl (by omega) (fun _ => rfl)

noncomputable def multi (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine 1) (b : Bool) :=
  A.runWith (CPACipher.cpaOracle p (Cipher.cipherLaw p I) b) (Cipher.paramsWord p) ()

theorem output_equiv (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine 1) (j Q : ℕ) (b : Bool)
    (hP : ProbOracleComp.IsQueryBounded (A.machine.runOracle A.time (Cipher.paramsWord p)) Q) :
    outputsOne (experiment p I Q j A b) =
      outputsOne (Cipher.ssExp p I b (MultiKeyFixedIndex.machine p I (I.machine Cipher.Alg.enc).time j A)) := by
  calc
    _ = outputsOne (game p I Q (cut j b) A) := congrArg outputsOne (adjacent p I Q j A b)
    _ = _ := (probability _).trans ((congrArg (fun d : PMF Word => (d [true]).toReal)
      (ss_output p I A j Q b hP).symm).trans (probability _).symm)

theorem bound (p : Cipher.Params) (I : Impl Cipher.sig) (A : Machine 1) (Q : ℕ) (ht : 0 < Q)
    (hP : ProbOracleComp.IsQueryBounded (A.machine.runOracle A.time (Cipher.paramsWord p)) Q) :
    ∃ j : Fin Q,
      let B := MultiKeyFixedIndex.machine p I (I.machine Cipher.Alg.enc).time j A
      B.cost ≤ MultiKeyFixedIndex.budget p A.time (I.machine Cipher.Alg.enc).time (I.machine Cipher.Alg.enc).cost*A.cost ∧
      |outputsOne (multi p I A false)-outputsOne (multi p I A true)| ≤
        Q*|outputsOne (Cipher.ssExp p I false B)-outputsOne (Cipher.ssExp p I true B)| := by
  let P := A.machine.runOracle A.time (Cipher.paramsWord p)
  obtain ⟨j,hj⟩ := MultiKeyProgramHybrid.gap p I P Q ht hP
  let B := MultiKeyFixedIndex.machine p I (I.machine Cipher.Alg.enc).time j A
  have e (b) : outputsOne (MultiKeyProgramHybrid.oneGame p I P Q j b) = outputsOne (Cipher.ssExp p I b B) :=
    output_equiv p I A j Q b hP
  refine ⟨j,MultiKeyFixedIndex.cost p I (I.machine Cipher.Alg.enc).time j A,?_⟩
  exact hj.trans_eq (congrArg₂ (fun x y : ℝ => (Q:ℝ)*|x-y|) (e false) (e true))


theorem bits (p : Cipher.Params) (I : Impl Cipher.sig) (sec : ℕ) (A : Machine 1)
    (hss : Cipher.SemanticallySecure p I)
    (hbudget : 2^sec*A.time^2*MultiKeyFixedIndex.budget p A.time (I.machine Cipher.Alg.enc).time
      (I.machine Cipher.Alg.enc).cost ≤ 2^p.secBits) :
    IndistBits sec A.cost (outputsOne (multi p I A false)) (outputsOne (multi p I A true)) := by
  by_cases hz : A.time=0
  · have eq : multi p I A false=multi p I A true := by
      unfold multi Machine.runWith
      rw [hz]
      rfl
    simp [IndistBits,eq]
  obtain ⟨j,hcost,hadv⟩ := bound p I A A.time (Nat.pos_of_ne_zero hz) (Turing.MultiTapePTM.query_bounds_runOracle ..).1
  let B := MultiKeyFixedIndex.machine p I (I.machine Cipher.Alg.enc).time j A
  let V := MultiKeyFixedIndex.budget p A.time (I.machine Cipher.Alg.enc).time (I.machine Cipher.Alg.enc).cost
  let d := outputsOne (multi p I A false)-outputsOne (multi p I A true)
  let a := outputsOne (Cipher.ssExp p I false B)-outputsOne (Cipher.ssExp p I true B)
  change |d|≤A.time*|a| at hadv
  change B.cost≤V*A.cost at hcost
  have hsq := pow_le_pow_left₀ (abs_nonneg d) hadv 2
  rw [sq_abs,mul_pow,sq_abs] at hsq
  have hs : (2:ℝ)^p.secBits*a^2 ≤ B.cost := hss B
  have hb : (2:ℝ)^sec*(A.time:ℝ)^2*(V:ℝ) ≤ (2:ℝ)^p.secBits := by exact_mod_cast hbudget
  have hc : (B.cost:ℝ)≤(V:ℝ)*A.cost := by exact_mod_cast hcost
  have hp : 0 < (2:ℝ)^p.secBits := by positivity
  change (2:ℝ)^sec*d^2 ≤ A.cost
  apply (le_of_mul_le_mul_left ?_ hp)
  calc
    (2:ℝ)^p.secBits*(2^sec*d^2) ≤ 2^p.secBits*(2^sec*((A.time:ℝ)^2*a^2)) := by gcongr
    _ = (2^sec*(A.time:ℝ)^2)*(2^p.secBits*a^2) := by ring
    _ ≤ (2^sec*(A.time:ℝ)^2)*((V:ℝ)*A.cost) := mul_le_mul_of_nonneg_left (hs.trans hc) (by positivity)
    _ = (2^sec*(A.time:ℝ)^2*V)*A.cost := by ring
    _ ≤ _ := by gcongr

end Foundations.MultiKeyFixedGame
