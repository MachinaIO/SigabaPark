import Definitions.Def_Foundations_SessionHybrid
import Definitions.Def_Foundations_HashHistory
import Definitions.Def_Foundations_QFetchU
/-! Boneh–Shoup Theorem 18.5, with the n-use indexing correction. Hash the input forwards q times, rearrange the framed history into chronological order, and use the public-input fetch compiler plus private-stream oracle inlining. The reduction preserves the adversary’s private state and coins throughout the session. -/
namespace Foundations.ChainReplay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Inline Cslib Turing MultiTapeTM GlueP GGMHM ElGamalM
open StreamSessions (Word State enc packed step)
def width (w n : ℕ) := n*(2*w+1)
def stack (w : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 0
  | n+1 => .prim (.copy 1 0) ⨾ dropL 1 (width w n) ⨾ putW 2 [] ⨾ rdN 2 1 39 (w+1) ⨾
    .prim (.snoc 41 true) ⨾ mvL 41 2 w ⨾ stack w n
def format (w n : ℕ) := putW 41 [false] ⨾ stack w n
noncomputable def prepare (w n : ℕ) := boundedM (format w n) (width w n)
theorem shape (w n : ℕ) : (stack w n).LoopFree ∧ (stack w n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    refine ⟨⟨trivial,lf_dropL ..,loopFree_putW ..,lf_rdN ..,trivial,lf_mvL ..,ih.1⟩,?_⟩
    unfold stack
    repeat' first | exact cf_rdN .. | exact cf_mvL .. | exact cf_dropL .. | exact coinFree_putW .. | exact ih.2 | rfl | apply SchnorrM.SchnorrImpl.cf_seq
theorem format_shape (w n : ℕ) : (format w n).LoopFree ∧ (format w n).CoinFree :=
  ⟨⟨loopFree_putW ..,(shape ..).1⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (shape ..).2⟩
theorem tuple_len (w : ℕ) (xs : List Word) (ok : ∀ x∈xs,x.length=w) :
    (encodeTuple xs).length=width w xs.length := by
  induction xs with
  | nil => simp [width,encodeTuple_nil]
  | cons x xs ih =>
    rw [encodeTuple_cons,List.length_append,ih (fun y hy=>ok y (.tail _ hy))]
    simp [width,ok x (.head _),Nat.succ_mul];omega
theorem stack_law (w : ℕ) (xs : List Word) (tail : Word) (s : Store 42)
    (ok : ∀ x∈xs,x.length=w) (src : s 0=encodeTuple xs ++tail) (clean : s 39=[]) :
    run (stack w xs.length) s 41=s 41++packed xs.reverse := by
  induction xs using List.reverseRecOn generalizing s tail with
  | nil => simp [stack,run_nop,packed]
  | append_singleton xs x ih =>
    have wd := ok x (by simp)
    have old (y) (hy : y∈xs) := ok y (by simp [hy])
    have eq : encodeTuple (xs++[x])=encodeTuple xs++frame x := by simp [RevocationTree.Batch.encode_append,encodeTuple_single]
    have input : s 0=encodeTuple xs++(frame x++tail) := by simpa [eq,List.append_assoc] using src
    have drop : (s 0).drop (width w xs.length)=frame x++tail := by rw [input,←tuple_len w xs old,List.drop_left]
    simp only [List.length_append,List.length_singleton,stack,run_seq,run_prim,Prim.apply,run_dropL,run_putW]
    rw [run_rdN (show (2:Fin 42)≠1 by decide) (by decide) (by decide) x tail _ _ (by simp [drop]) (by simp [clean]) (by omega),
      run_mvL (show (41:Fin 42)≠2 by decide)]
    rw [ih (frame x++tail) _ old (by simp [input]) (by simp [clean])]
    simp [packed,List.take_of_length_le wd.le,List.append_assoc]

theorem prepare_law (w : ℕ) (xs : List Word) (ok : ∀ x∈xs,x.length=w) :
    (prepare w xs.length).run (encodeTuple xs)=PMF.pure (enc (some xs.reverse)) := by
  rw [prepare,run_boundedM _ (format_shape ..).1 (format_shape ..).2,List.take_of_length_le (by rw [tuple_len w xs ok];omega),format,run_seq,run_putW,
    stack_law w xs [] _ ok (by simp [inputStore]) (by simp [inputStore])]
  simp [enc]
noncomputable def pop (q : Fin 1 × Word) (st : State) := StreamSessions.oracle (0,q.2) st
noncomputable def both (q : Fin 2 × Word) (st : State) := StreamSessions.oracle (0,q.2) st
noncomputable def fetch (w : ℕ) (A : Machine 1) := QFetchU.machine [] w A
def base (w L : ℕ) := StreamSessions.count w L*(2*(L+1+StreamSessions.count w L)+5)
def slope (w L : ℕ) := 2*StreamSessions.count w L
noncomputable def handler (w L : ℕ) (_ : Fin 2) : Routine (2+3) :=
  Routine.ofXProg (.prog (StreamSessions.program w L 0)) (fun _ => L+1)
noncomputable def compiled (w L : ℕ) (A : Machine 1) :=
  (fetch w A).inlineOracleInit (handler w L) [] (L+1) (base w L+slope w L*2) (max w 1)
theorem runs (w L : ℕ) (A : Machine 1) (vk : Word) (xs : List Word)
    (valid : StreamSessions.ok w L (some (vk::xs))) :
    (compiled w L A).run (enc (some (vk::xs))) =
      (A.runWith pop vk (some xs)).map (fun z => pairOut z.1 (enc z.2)) := by
  let B := fetch w A
  have h := StreamSessions.handles w L B
  have handles : HandlesP B (handler w L) both enc (StreamSessions.ok w L) (base w L) (slope w L) (max w 1) := {
    runs := by
      intro o q st _ ok
      obtain ⟨lf,cf,cnt⟩ := StreamSessions.flags w L 0
      have e : XProg.law (.prog (StreamSessions.program w L 0)) (layout q [] (enc st)) =
          (both (o,q) st).map (fun z => layout q z.1 (enc z.2)) := by
        rw [Kit.law_eq_run_flat_of_coinFree (.prog (StreamSessions.program w L 0)) cf]
        simpa [both,StreamSessions.oracle,XProg.flat] using congrArg PMF.pure (StreamSessions.run_program w L 0 q st ok)
      rw [←e]
      apply (StreamCipher.Handler.runsIn_ofXProg (.prog (StreamSessions.program w L 0)) (ElGamalM.wf_of_lf _ lf)
        (fun _=>L+1) (fun _=>q.length+L+1) _ ?_).mono
      · change timeBoundT (StreamSessions.program w L 0) _ ≤ _
        apply (timeBoundT_le_pcount _ lf _ (fun _ => le_rfl)).trans
        calc _ ≤ StreamSessions.count w L*(2*(q.length+L+1+StreamSessions.count w L)+5) := by gcongr
             _ = _ := by unfold base slope;ring
      · have z := StreamSessions.enc_len w L st ok
        intro j;fin_cases j <;> simp [layout] <;> omega
    inv := fun _ q st hq hs z hz => h.inv 0 q st hq hs z hz }
  have eq := B.run_inlineOracleInitP (handler w L) [] both enc (StreamSessions.ok w L) (L+1) (base w L) (slope w L) (max w 1) handles
    (fun st hs => StreamSessions.enc_len w L st hs) (some (vk::xs)) valid _ rfl
  have bound : ∀ z∈(both (Fin.last 1,[]) (some (vk::xs))).support,z.1.length≤w := by
    intro z hz
    have e : z=(vk,some xs) := by simpa [both,StreamSessions.oracle,StreamSessions.step] using hz
    simpa [e] using (valid.1 vk (.head _)).le
  have fe := QFetchU.machine_law (x:=[]) [] w both A (some (vk::xs)) bound
  change B.runWith both [] (some (vk::xs)) = _ at fe
  simp only [both,StreamSessions.oracle,StreamSessions.step,if_pos rfl,PMF.pure_bind] at fe
  have same : (fun q:Fin 1 × Word => both (q.1.castSucc,q.2))=pop := by funext q st;rfl
  rw [same] at fe
  rw [fe] at eq
  simpa only [compiled,B,both,pop,Nat.zero_mul,Nat.add_zero,ite_true] using eq

noncomputable def takeM (w : ℕ) := boundedM (mvL 41 0 w) w
theorem take_law (w : ℕ) (x : Word) : (takeM w).run x=PMF.pure (x.take w) := by
  rw [takeM,run_boundedM _ (lf_mvL ..) (cf_mvL ..)]
  simp [run_mvL (show (41:Fin 42)≠0 by decide),inputStore,List.take_take]
def L (w q : ℕ) := (q+1)*(w+1)
noncomputable def inverter (M : Machine) (A : Machine 1) (w q : ℕ) :=
  (HashHistory.machine M w q).andThenLin ((prepare w (q+1)).andThenLin ((compiled w (L w q) A).andThenLin (takeM w)))
noncomputable def factor (w q : ℕ) :=
  let ci := initFactor (handler w (L w q)) (base w (L w q)+slope w (L w q)*2) (max w 1) 0 (L w q+1)
  500000*HashHistory.overhead w q *
    (500000*TokenPrediction.wire (width w (q+1)) (format w (q+1)).pcount*
      (500000*(ci*QFetchU.factor 1 0 w)*TokenPrediction.wire w (mvL (41:Fin 42) 0 w).pcount))
theorem cost (M : Machine) (A : Machine 1) (w q : ℕ) :
    (inverter M A w q).cost ≤ factor w q*M.cost^6*A.cost := by
  let B := fetch w A
  have ci := B.cost_inlineOracleInit_le (handler w (L w q))
      [] (L w q+1) (base w (L w q)+slope w (L w q)*2) (max w 1)
  have cb := QFetchU.machine_cost [] w A
  have cp := cost_boundedM_le (format w (q+1)) (format_shape ..).1 (width w (q+1))
  have ct := cost_boundedM_le (mvL (41:Fin 42) 0 w) (lf_mvL ..) w
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (HashHistory.cost M w q)) (Machine.cost_andThenLin_le_mul ..)).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ cp) (Machine.cost_andThenLin_le_mul ..))).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (ci.trans (Nat.mul_le_mul_left _ cb))) ct))).trans
  unfold factor TokenPrediction.wire
  dsimp only [List.length_nil]
  apply le_of_eq
  ac_rfl
def current (H : Word → Word) (n : ℕ) (key : Word) (q : ℕ) := H^[n-q] key
def transcript (F : ℕ → Word) (i : ℕ) : ℕ → List Word
  | 0 => []
  | n+1 => F (i+1) :: transcript F (i+1) n

theorem transcript_snoc (F : ℕ → Word) (i q : ℕ) :
    transcript F i (q+1)=transcript F i q ++ [F (i+q+1)] := by
  induction q generalizing i with
  | zero => simp [transcript]
  | succ q ih => simpa only [transcript,List.cons_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using congrArg (List.cons (F (i+1))) (ih (i+1))

theorem chronological (H : Word → Word) (n : ℕ) (key : Word) (q : ℕ) (hq : q≤n) :
    (HashHistory.words H (current H n key q) q).reverse =
      current H n key 0 :: transcript (current H n key) 0 q := by
  induction q with
  | zero => simp [HashHistory.words,IteratePassword.history,transcript]
  | succ q ih =>
    have e : H (current H n key (q+1))=current H n key q := by
      unfold current;rw [show n-q=n-(q+1)+1 by omega,Function.iterate_succ_apply']
    change (current H n key (q+1)::HashHistory.words H (H (current H n key (q+1))) q).reverse=_
    rw [e,List.reverse_cons,ih (by omega),transcript_snoc]
    simp
theorem words_shape (H : Word → Word) (w : ℕ) (len : ∀ x : Word,x.length=w → (H x).length=w)
    (y : Word) (hy : y.length=w) (q : ℕ) :
    (HashHistory.words H y q).length=q+1 ∧ ∀ x∈HashHistory.words H y q,x.length=w := by
  induction q generalizing y with
  | zero => simp [HashHistory.words,IteratePassword.history,hy]
  | succ q ih =>
    obtain ⟨n,k⟩ := ih (H y) (len y hy)
    exact ⟨congrArg Nat.succ n,fun _ hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hy) (k _)⟩
theorem packed_len (w : ℕ) (xs : List Word) (size : ∀ x∈xs,x.length=w) :
    (packed xs).length=xs.length*(w+1) := by
  induction xs with
  | nil => simp [packed]
  | cons x xs ih =>
    change (true::(x++packed xs)).length=_
    simp [ih (fun z hz => size z (.tail _ hz)),size x (.head _),Nat.succ_mul];omega

theorem inverter_law (M : Machine) (A : Machine 1) (H : Word → Word) (w n q : ℕ)
    (key : Word) (hk : key.length=w) (hq : q≤n)
    (len : ∀ x : Word,x.length=w → (H x).length=w)
    (hash : ∀ x : Word,x.length=w → M.run x=PMF.pure (H x)) :
    let f := current H n key
    (inverter M A w q).run (f q) =
      (A.runWith pop (f 0) (some (transcript f 0 q))).map
        (fun z => (pairOut z.1 (enc z.2)).take w) := by
  let f := current H n key
  let xs := HashHistory.words H (f q) q
  have hy : (f q).length=w := HashHistory.len_cur H w len key hk (n-q)
  obtain ⟨xl,xw⟩ := words_shape H w len (f q) hy q
  have ch : xs.reverse=f 0::transcript f 0 q := chronological H n key q hq
  have good : StreamSessions.ok w (L w q) (some xs.reverse) := by
    have xw' : ∀ x∈xs.reverse,x.length=w := fun x hx => xw x (List.mem_reverse.mp hx)
    exact ⟨xw',by rw [packed_len w xs.reverse xw',List.length_reverse];exact le_of_eq (congrArg (·*(w+1)) xl)⟩
  rw [ch] at good
  have pre := prepare_law w xs xw
  rw [show xs.length=q+1 from xl,ch] at pre
  change (inverter M A w q).run (f q)=_
  rw [inverter,Machine.run_andThenLin,HashHistory.run_machine M H w q len hash _ hy,PMF.pure_bind,Machine.run_andThenLin,pre,PMF.pure_bind,
    Machine.run_andThenLin,runs w (L w q) A _ _ good,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext z;exact take_law .. 
end Foundations.ChainReplay
