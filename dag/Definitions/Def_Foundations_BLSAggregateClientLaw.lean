import Definitions.Def_Foundations_BLSAggregateClient

/-! # Exact memoized execution of the aggregate BLS solver -/
namespace Foundations.BLSAggregateClient
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSSimulation BLSAggregateROM
open BLSAggregateSimulation BLSAggregateAccepted BLSAggregateOutput
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

theorem evpure {X : Type} (f : Tab (I:=I) P) (x : X) : eval P f (pure x) = PMF.pure x := rfl
theorem evbind {X Y : Type} (f : Tab (I:=I) P) (p : Client (I:=I) P X) (k : X → Client (I:=I) P Y) :
    eval P f (p >>= k) = (eval P f p).bind (fun x => eval P f (k x)) := OracleComp.evalWith_bind .. 

theorem evmap {X Y : Type} (f : Tab (I:=I) P) (p : Client (I:=I) P X) (g : X → Y) :
    eval P f (g <$> p) = (eval P f p).map g := OracleComp.evalWith_map ..

theorem install_law (f : Tab (I:=I) P) (pop : Bool) (pk : Key P) (u : BasePoint) :
    eval P f (start P pop pk u) = PMF.pure (install P pop pk u (pops P f)) := by
  simp only [start,evbind,eval_pop,PMF.pure_bind,evpure,install]

theorem call_law (f : Tab (I:=I) P) (pop : Bool) (pk k : Key P) (v : BasePoint) (i : I) :
    eval P f (call P pop pk v k i) = PMF.pure (hashWord P v
      ((pop || decide (k=pk)) && marks P f i) (digest P pop (masks P f) k i)) := by
  simp only [call,evbind,eval_sample,PMF.pure_bind,evpure]

theorem hash_law (f : Tab (I:=I) P) (pop : Bool) (pk : Key P) (v : BasePoint) (w : Word) :
    eval P f (hash P code pop pk v w) = PMF.pure ((hashAnswer P code pop pk v (marks P f) (masks P f) w).getD []) := by
  cases pop
  · cases ha : decodeArgs 2 w with
    | none => simp [hash,hashAnswer,ha,evpure]
    | some args =>
      rcases args with _|⟨u,_|⟨m,_|⟨z,zs⟩⟩⟩ <;> simp [hash,hashAnswer,ha,evpure]
      cases hk : readKey P u <;> cases hm : decodeBy code m <;> simp [hk,hm,evpure,call_law,digest]
  · cases h : decodeBy code w <;> simp [hash,hashAnswer,h,evpure,call_law,digest]

theorem handler_law (f : Tab (I:=I) P) (pop : Bool) (Q : ℕ) (pk : Key P) (u v : BasePoint)
    (q : Fin (if pop then 3 else 2) × Word) (s : List I) :
    eval P f (handler P code pop Q pk u v q s) =
      simulate P code pop Q pk u v (marks P f) (masks P f) (pops P f) q s := by
  by_cases h0 : q.1.val=0
  · cases hm : decodeBy code q.2 <;> by_cases hs : s.length<Q <;>
      simp [handler,simulate,BLSAggregateSimulation.route,h0,hm,hs,evpure,evbind,eval_sample] <;> rw [evmap,eval_sample,PMF.pure_map]
  · by_cases h1 : q.1.val=1
    · simp [handler,simulate,BLSAggregateSimulation.route,h0,h1,evbind,hash_law,evpure]
      rw [evmap,hash_law,PMF.pure_map]
    · cases hk : readKey P q.2 <;> simp [handler,simulate,BLSAggregateSimulation.route,h0,h1,hk,evbind,eval_pop,evpure] <;> rw [evmap,eval_pop,PMF.pure_map]

theorem load_law (f : Tab (I:=I) P) (pop : Bool) (pk : Key P) (ss : List (Submitted P I)) :
    eval P f (ss.mapM (loadRow P pop pk)) =
      PMF.pure (ss.map (wire P pop pk.val (marks P f) (masks P f) (pops P f))) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.mapM_cons,loadRow,evbind,eval_sample,eval_pop,PMF.pure_bind,evpure,List.map_cons,wire] at ih ⊢
    rw [ih,PMF.pure_bind]

private theorem parsed_map {X Y Z : Type} (args : Option (List Word)) (vec : Word → Option (List Word))
    (messages : List Word → Option X) (sub : List Word → X → Option Y) (N : ℕ) (F : Y × Word → Z) :
    (do let [ks,ms,sig] ← args | none
        let kv ← vec ks
        let mv ← vec ms
        if kv.length ≠ mv.length ∨ N < kv.length then none else
          let msgs ← messages mv
          let ss ← sub kv msgs
          return F (ss,sig)) =
    (do let [ks,ms,sig] ← args | none
        let kv ← vec ks
        let mv ← vec ms
        if kv.length ≠ mv.length ∨ N < kv.length then none else
          let msgs ← messages mv
          let ss ← sub kv msgs
          return (ss,sig) : Option (Y × Word)).map F := by
  cases args with
  | none => rfl
  | some l =>
    rcases l with _|⟨ks,_|⟨ms,_|⟨sig,_|⟨k,ks'⟩⟩⟩⟩ <;> simp
    cases vec ks <;> simp
    cases vec ms <;> simp
    split <;> simp

noncomputable def encodeRows (f : Tab (I:=I) P) (pop : Bool) (pk : Key P) (p : List (Submitted P I) × Word) :=
  (p.1.map (wire P pop pk.val (marks P f) (masks P f) (pops P f)),p.2)

theorem last_eval (f : Tab (I:=I) P) (pop : Bool) (N : ℕ) (pk : Key P) (w : Word) :
    eval P f (last P code pop N pk w) = PMF.pure ((parsed P code pop N w).map (encodeRows P f pop pk)) := by
  unfold last
  cases parsed P code pop N w with
  | none => exact evpure P f _
  | some pair =>
    rcases pair with ⟨ss,sig⟩
    rw [evbind,load_law,PMF.pure_bind,evpure]
    rfl

theorem output_parsed (f : Tab (I:=I) P) (pop : Bool) (N : ℕ) (pk : Key P) (w : Word) (T : Transfer P) :
    BLSAggregateOutput.extract P code pop T N pk.val (marks P f) (masks P f) (pops P f) w =
    ((parsed P code pop N w).map (fun x => output P pop T (some (encodeRows P f pop pk x)))).getD (PMF.pure []) := by
  exact congrArg (fun z => Option.getD z (PMF.pure []))
    (parsed_map (decodeArgs 3 w) AggregateSignature.decodeVec (List.mapM (decodeBy code))
      (rows P pop) N (fun x => output P pop T (some (encodeRows P f pop pk x))))

theorem last_law (f : Tab (I:=I) P) (pop : Bool) (N : ℕ) (pk : Key P) (w : Word) (T : Transfer P) :
    (eval P f (last P code pop N pk w)).bind (output P pop T) =
      BLSAggregateOutput.extract P code pop T N pk.val (marks P f) (masks P f) (pops P f) w := by
  rw [last_eval,PMF.pure_bind,output_parsed]
  cases parsed P code pop N w <;> rfl

theorem fixed_law (f : Tab (I:=I) P) (pop : Bool) (Q N : ℕ) (pk : Key P) (u v : BasePoint)
    (A : Machine (if pop then 3 else 2)) (T : Transfer P) :
    (eval P f (client P code pop Q N pk u v A)).bind (output P pop T) =
      BLSAggregateBound.run P code pop Q N T A pk u v (marks P f) (masks P f) (pops P f) := by
  have hp (x : Word) : eval P f (play P code pop Q pk u v A x) =
      A.runWith (simulate P code pop Q pk u v (marks P f) (masks P f) (pops P f)) x [] := by
    unfold play eval BLSOnlineReduction.evaluate
    rw [ProbOracleComp.evalWith_run_interpret]
    change ProbOracleComp.runWith (fun q s => eval P f (handler P code pop Q pk u v q s)) _ [] = _
    simp_rw [handler_law]
    rfl
  simp only [client,evbind,install_law,PMF.pure_bind,hp,PMF.bind_bind,BLSAggregateBound.run]
  exact congrArg _ (funext (fun x => last_law P code f pop N pk x.1 T))

end Foundations.BLSAggregateClient
