import Definitions.Def_Foundations_ROM
import SigabaNeoStd.Machines.Inline.Routine

/-! # Streaming tape program for a ROM hash evaluation
One fixed transition table skips the framed parameter word, strips the frames from the remaining
arguments, submits their concatenation on channel zero, and writes the single framed reply.
There are six control states and zero work tapes. Input and output lengths affect only the clock.
The single-argument case is key derivation; the two-argument case is secret-prefix evaluation.
-/
namespace Foundations.ROMHashMachine
open SigabaNeo Cslib Turing MultiTapeMachine ROM

/-- Four input states: read a parameter marker, skip its payload, read an argument marker,
or copy its payload. The remaining two states frame the oracle reply. -/
def inputStep (q : Fin 4) (b : Bool) : Fin 4 × Option Bool :=
  if q = 0 then (if b then 1 else 2,none)
  else if q = 1 then (0,none)
  else if q = 2 then (if b then 3 else 2,none)
  else (2,some b)

abbrev Phase := Fin 4 ⊕ Bool

def action (d : SignType) (out : Option Bool) (next : Option Phase) : Turing.Action 0 Bool Phase :=
  ⟨d,fun _ => (none,0),out,next⟩

def tape : MultiTapePTM 0 Bool Phase (Fin 1) where
  initial := .inl 0
  tr q inp _ ans _ := match q with
    | .inl j => match inp with
      | some b => let t := inputStep j b
                  .step (action 1 none (some (.inl t.1))) (fun _ => t.2) (fun _ => 0)
      | none => .query 0 (.inr false)
    | .inr false => match ans 0 with
      | some _ => .step (action 0 (some true) (some (.inr true))) (fun _ => none) (fun _ => 0)
      | none => .step (action 0 (some false) none) (fun _ => none) (fun _ => 0)
    | .inr true => .step (action 0 (ans 0) (some (.inr false))) (fun _ => none) (fun _ => 1)

def clock (inputCap outputCap : ℕ) := inputCap + 2*outputCap + 2
noncomputable def machine (inputCap outputCap : ℕ) : Machine 1 :=
  Machine.ofPTMOps tape (clock inputCap outputCap)

theorem deterministic (i o : ℕ) : (machine i o).Deterministic := by
  intro q a w ans
  rfl

theorem uniform_cost (i o : ℕ) : (machine i o).cost = i + 2*o + 2 + 1296 := by
  change clock i o + (Machine.ofPTMOps tape _).descLen = _
  rw [Machine.descLen_ofPTMOps]
  simp [clock,Machine.entryBits,Fintype.card_sum]
  <;> decide

def scan : Fin 4 → Word → Word → (Fin 4 × Word)
  | q,buf,[] => (q,buf)
  | q,buf,b::tail => let t := inputStep q b
                     scan t.1 (buf ++ t.2.toList) tail

theorem scan_frame (x tail buf : Word) :
    scan 0 buf (MultiTapeTM.frame x ++ tail) = scan 2 buf tail ∧
    scan 2 buf (MultiTapeTM.frame x ++ tail) = scan 2 (buf ++ x) tail := by
  induction x generalizing buf with
  | nil => simp [MultiTapeTM.frame,scan,inputStep]
  | cons b bs ih =>
    rw [show MultiTapeTM.frame (b::bs) = true :: b :: MultiTapeTM.frame bs from rfl]
    simp only [List.cons_append,scan,inputStep,reduceCtorEq,ite_true,ite_false,
      Option.toList_none,Option.toList_some,List.append_nil] <;> simp [ih,List.append_assoc]

theorem scan_args (xs : List Word) (buf : Word) :
    scan 2 buf (encodeTuple xs) = (2,buf ++ xs.flatten) := by
  induction xs generalizing buf with
  | nil => simp [encodeTuple,scan]
  | cons x xs ih =>
    change scan 2 buf (MultiTapeTM.frame x ++ encodeTuple xs) = _
    rw [(scan_frame ..).2,ih]
    simp

theorem scan_tuple (pw : Word) (xs : List Word) :
    scan 0 [] (encodeTuple (pw::xs)) = (2,xs.flatten) := by
  change scan 0 [] (MultiTapeTM.frame pw ++ encodeTuple xs) = _
  rw [(scan_frame ..).1,scan_args,List.nil_append]

abbrev CfgT (x : Word) := Config 0 Bool Phase (Fin 1) x

def cfg {x : Word} (q : Option Phase) (pos : Fin (x.length+2))
    (buf reply : Word) (j : ℤ) (out : Word) : CfgT x :=
  ⟨⟨q,pos,fun _ _ => none,fun _ => 0,out⟩,fun _ => ⟨buf,reply,j⟩⟩

theorem cfg_step {x : Word} (q next : Option Phase) (pos : Fin (x.length+2))
    (buf reply out : Word) (j : ℤ) (d ad : SignType) (o put : Option Bool) :
    (cfg q pos buf reply j out).step (action d o next) (fun _ => put) (fun _ => ad) =
      cfg next (moveInputPos pos d) (buf ++ put.toList) reply (j + ad) (out ++ o.toList) := by
  apply Config.ext
  · apply Cfg.ext <;> first | rfl | (funext i; exact i.elim0)
  · funext i
    rfl

abbrev O (σ : Type) := Fin 1 × Word → StateT σ PMF Word
noncomputable def law {σ : Type} {x : Word} (oracle : O σ) (t : ℕ) (c : CfgT x) (s : σ) :=
  ProbOracleComp.runWith oracle (tape.runOracleConfigFrom t c) s

theorem scan_law {σ : Type} (oracle : O σ) (x : Word) (s : σ) (t : ℕ) (tail : Word) :
    ∀ (pre : Word) (hx : x = pre ++ tail) (q : Fin 4) (buf : Word),
    law oracle (tail.length+t) (cfg (x := x) (some (.inl q)) ⟨pre.length+1,by simp [hx] <;> omega⟩ buf [] 0 []) s =
    law oracle t (cfg (x := x) (some (.inl (scan q buf tail).1)) ⟨x.length+1,by omega⟩
      (scan q buf tail).2 [] 0 []) s := by
  induction tail with
  | nil => intro pre hx q buf; subst x; simp [scan]
  | cons b rest ih =>
    intro pre hx q buf
    let pos : Fin (x.length+2) := ⟨pre.length+1,by simp [hx] <;> omega⟩
    have input : (cfg (some (.inl q)) pos buf [] 0 []).tapes.inputSymbol = some b := by
      rw [Cfg.inputSymbol_eq_inputAt]
      simp [cfg,pos,inputAt,hx]
    change law oracle ((b::rest).length+t) (cfg (some (.inl q)) pos buf [] 0 []) s = _
    unfold law
    rw [show (b::rest).length+t = (rest.length+t)+1 by simp <;> omega]
    rw [law_succ_det (q := .inl q) (action := action 1 none (some (.inl (inputStep q b).1)))
      (symbol := fun _ => (inputStep q b).2) (move := fun _ => 0) _ _ _ _ _ rfl
      (by intro bit; simp only [tape,input]),cfg_step]
    have hn : moveInputPos pos 1 =
        (⟨(pre++[b]).length+1,by simp [hx] <;> omega⟩ : Fin (x.length+2)) := by
      refine (moveInputPos_pos_of_ne_right pos (by simp [pos,hx] <;> omega)).trans ?_
      apply Fin.ext; simp [pos] <;> omega
    rw [hn]
    exact ih (pre++[b]) (by simpa using hx) (inputStep q b).1 (buf++(inputStep q b).2.toList)

def bits (w : Word) := w.flatMap (fun b => [true,b])
def lastPos (x : Word) : Fin (x.length+2) := ⟨x.length+1,by omega⟩
def copying (x reply pre : Word) (tag : Bool) (out : Word) :=
  cfg (x := x) (some (.inr tag)) (lastPos x) [] reply pre.length out
def finished (x y : Word) :=
  cfg (x := x) none (lastPos x) [] y y.length (MultiTapeTM.frame y)

theorem copy_law {σ : Type} (oracle : O σ) (x reply : Word) (s : σ) (extra : ℕ)
    (tail : Word) : ∀ (pre : Word), reply = pre++tail →
    law oracle (2*tail.length+1+extra) (copying x reply pre false (bits pre)) s =
      PMF.pure (finished x reply,s) := by
  induction tail with
  | nil =>
    intro pre h
    simp only [List.append_nil] at h
    subst pre
    unfold law copying
    rw [show 2 * ([] : Word).length + 1 + extra = extra+1 by simp <;> omega]
    rw [law_succ_det (q := .inr false) (action := action 0 (some false) none)
      (symbol := fun _ => none) (move := fun _ => 0) _ _ _ _ _ rfl
      (by intro bit; simp [tape,cfg,Config.answerSymbols,Channel.answerSymbol]),cfg_step,
      law_halted _ _ _ _ _ rfl]
    simp [finished,bits,MultiTapeTM.frame]
  | cons b rest ih =>
    intro pre hx
    have hs (tag : Bool) (out : Word) : (copying x reply pre tag out).answerSymbols 0 = some b := by
      simp [copying,cfg,Config.answerSymbols,Channel.answerSymbol,hx]
    unfold law
    rw [show 2*(b::rest).length+1+extra = (2*rest.length+1+extra+1)+1 by simp <;> omega]
    rw [law_succ_det (q := .inr false) (action := action 0 (some true) (some (.inr true)))
      (symbol := fun _ => none) (move := fun _ => 0) _ _ _ _ _ rfl
      (by intro bit; simp [tape,hs])]
    have one : (copying x reply pre false (bits pre)).step (action 0 (some true) (some (.inr true)))
        (fun _ => none) (fun _ => 0) = copying x reply pre true (bits pre ++ [true]) := by
      unfold copying; rw [cfg_step]; simp
    rw [one,law_succ_det (q := .inr true) (action := action 0 (some b) (some (.inr false)))
      (symbol := fun _ => none) (move := fun _ => 1) _ _ _ _ _ rfl
      (by intro bit; simp [tape,hs])]
    have two : (copying x reply pre true (bits pre ++ [true])).step
        (action 0 (some b) (some (.inr false))) (fun _ => none) (fun _ => 1) =
        copying x reply (pre++[b]) false (bits (pre++[b])) := by
      unfold copying; rw [cfg_step]; simp [bits,List.append_assoc]
    rw [two]; exact ih _ (by simpa using hx)

theorem machine_law {σ : Type} (oracle : O σ) (pw : Word) (xs : List Word) (I L : ℕ)
    (hin : (encodeTuple (pw::xs)).length ≤ I) (s : σ)
    (hout : ∀ r ∈ (oracle (0,xs.flatten) s).support, r.1.length ≤ L) :
    (machine I L).runWith oracle (encodeTuple (pw::xs)) s =
      (oracle (0,xs.flatten) s).map fun r => (encodeTuple [r.1],r.2) := by
  let x := encodeTuple (pw::xs)
  let rest := clock I L - x.length
  have init : tape.initialConfig x = cfg (some (.inl 0)) (x := x) ⟨1,by omega⟩ [] [] 0 [] := rfl
  have scanlaw := scan_law oracle x s rest x [] (by simp) 0 []
  rw [scan_tuple pw xs] at scanlaw
  change law oracle (x.length+rest) (cfg (x := x) (some (.inl 0)) ⟨1,by omega⟩ [] [] 0 []) s =
    law oracle rest (cfg (x := x) (some (.inl 2)) (lastPos x) xs.flatten [] 0 []) s at scanlaw
  rw [machine,Machine.runWith_ofPTMOps,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map]
  change (law oracle (clock I L) (tape.initialConfig x) s).map _ = _
  have tim : clock I L = x.length+rest := by dsimp [x,rest,clock]; omega
  rw [init,tim,scanlaw]
  have len : 2*L+2 ≤ rest := by dsimp [x,rest,clock]; omega
  have more : rest = (rest-1)+1 := by omega
  unfold law
  rw [more,law_succ_live (q := .inl 2) _ _ _ _ _ rfl]
  have blank : (cfg (x := x) (some (.inl 2)) (lastPos x) xs.flatten [] 0 []).tapes.inputSymbol = none := by
    rw [Cfg.inputSymbol_eq_inputAt]; simp [cfg,lastPos,inputAt]
  simp only [tape,blank,stepLaw,PMF.bind_const,PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have received : (cfg (x := x) (some (.inl 2)) (lastPos x) xs.flatten [] 0 []).receive 0 (.inr false) r.1 =
      copying x r.1 [] false [] := by
    refine Config.ext ?_ ?_
    · rfl
    · funext j; fin_cases j; simp [cfg,copying,Config.receive]
  have h := copy_law oracle x r.1 r.2 (rest-1-(2*r.1.length+1)) r.1 [] (by simp)
  have cap := hout r hr
  rw [show 2*r.1.length+1+(rest-1-(2*r.1.length+1)) = rest-1 by omega] at h
  change (law oracle (rest-1) _ r.2).map _ = _
  simp only [bits,List.flatMap_nil] at h
  rw [received,h,PMF.pure_map]
  simp [finished,cfg,encodeTuple,Prod.map_def]

end Foundations.ROMHashMachine
