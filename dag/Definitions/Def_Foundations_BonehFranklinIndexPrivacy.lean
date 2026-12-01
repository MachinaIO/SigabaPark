import Definitions.Def_Foundations_BonehFranklinReservedIndex

/-! # Native privacy with a pre-reserved DBDH hash point
The three adaptive ports share the indexed cache even across internal
extraction and encryption hash calls. A plain scalar cache projects to the
native ROM state. Its randomized representation reserves a single exponent
before the adversary runs. This experiment still uses honest master-based
extraction and encryption on every identity, including the marked identity.
-/
namespace Foundations.BonehFranklin.IndexPrivacy
open SigabaNeo Cslib ROM ReservedIndex
abbrev Log (S : Type) := S × List Word × List Word
def logs (pub : Bool) (i : Word) (l : List Word × List Word) :=
  if pub then (l.1,i::l.2) else (i::l.1,l.2)

noncomputable def hash {S : Type} (P : CP) (p : IBE.Params) (get : Word → S → PMF (ReservedIndex.S P × S))
    (pub : Bool) (i : Word) (s : Log S) : PMF (Word × Log S) :=
  if IBE.IsId p i then (get i s.1).map fun z => (P.val.g1 z.1.val,z.2,logs pub i s.2)
  else PMF.pure ([],s.1,logs pub i s.2)

def toROM (P : CP) (s : Log (Plain P)) : ROM.State :=
  ⟨s.1.map (fun z => (z.1,P.val.g1 z.2.val)),s.2.1,s.2.2⟩

theorem projected (P : CP) (p : IBE.Params) (pub : Bool) (i : Word) (s : Log (Plain P)) :
    (hash P p (plain P) pub i s).map (Prod.map id (toROM P)) =
      hashPoint P.val p pub i (toROM P s) := by
  have core := memoize_map (Function.Embedding.refl Word) (fun v : ReservedIndex.S P => P.val.g1 v.val)
    (fun _ : Word => BLSGroupROM.uniformScalar P) (fun _ => (Pairing.scalar P.val).map P.val.g1)
    (fun _ => (Adaptive.groupLaw P).symm) i s.1
  have obs : (plain P i s.1).map (fun z => (P.val.g1 z.1.val,z.2.map (fun v => (v.1,P.val.g1 v.2.val)))) =
    memoize (fun _ => (Pairing.scalar P.val).map P.val.g1) i (toROM P s).table := core
  by_cases ok : IBE.IsId p i
  · rw [hashPoint];simp only [ok,ite_true,←obs,PMF.map_comp,hash]
    cases pub <;> rfl
  · cases pub <;> simp [hash,ok,hashPoint,logs,record,toROM]

noncomputable def packLog (P : CP) (idx : ℕ) (s : Log (Plain P)) :=
  (pack P idx s.1).map (fun t => (t,s.2))
theorem hash_step (P : CP) (p : IBE.Params) (idx : ℕ) (pub : Bool) (i : Word) (s : Log (Plain P)) :
    (hash P p (plain P) pub i s).bind (fun z => (packLog P idx z.2).map (z.1,·)) =
      (packLog P idx s).bind (hash P p (hidden P idx) pub i) := by
  by_cases ok : IBE.IsId p i
  · have base := congrArg (PMF.map (fun z : ReservedIndex.S P × Hidden P => (P.val.g1 z.1.val,z.2,logs pub i s.2)))
      (ReservedIndex.step P idx i s.1)
    simpa only [hash,ok,ite_true,packLog,PMF.bind_map,PMF.map_comp,PMF.map_bind,Function.comp_def] using base
  · simp [hash,ok,packLog,PMF.bind_map,PMF.map_comp,PMF.map,Function.comp_def]

noncomputable def liftRel {S T : Type} (f : S → PMF T) (s : IBE.GameState × S) :=
  (f s.2).map (s.1,·)

/-- Lift an adaptive cache simulation through the cryptographic continuation
of each port. Scheme coins depend only on the returned hash point. -/
theorem lift_step {S T : Type} (g : P) (p : IBE.Params) (C : Components) (b : Bool) (u a)
    (h₁ : Bool → Word → S → PMF (Word × S)) (h₂ : Bool → Word → T → PMF (Word × T))
    (f : S → PMF T) (localLaw : ∀ pub i s, (h₁ pub i s).bind (fun r => (f r.2).map (r.1,·)) =
      (f s).bind (h₂ pub i)) (q s) :
    (Adaptive.reply g p C h₁ b u a q s).bind (fun z => (liftRel f z.2).map (z.1,·)) =
      (liftRel f s).bind (Adaptive.reply g p C h₂ b u a q) := by
  have ask (pub : Bool) (i : Word) (next : IBE.GameState) (k : Word → PMF Word) :
      ((h₁ pub i s.2).bind (fun r => (k r.1).map (fun w => (w,next,r.2)))).bind
        (fun z => (liftRel f z.2).map (z.1,·)) =
      (f s.2).bind (fun t => (h₂ pub i t).bind fun r => (k r.1).map fun w => (w,next,r.2)) := by
    have e := congrArg (fun D : PMF (Word × T) => D.bind fun r =>
      (k r.1).map fun w => (w,next,r.2)) (localLaw pub i s.2)
    simp only [PMF.bind_bind,PMF.bind_map,Function.comp_apply] at e
    rw [←e,PMF.bind_bind]
    congr 1;funext r
    simp only [PMF.bind_map,liftRel,PMF.map_comp,Function.comp_def,PMF.map,PMF.bind_bind,PMF.pure_bind]
    exact PMF.bind_comm .. 
  have same : (PMF.pure (([] : Word),s)).bind (fun z => (liftRel f z.2).map (z.1,·)) =
      (f s.2).bind (fun t => PMF.pure ([],s.1,t)) := by simp [liftRel,PMF.map_comp,PMF.map,Function.comp_def]
  simp only [liftRel,PMF.bind_map,Function.comp_def]
  by_cases pub : q.1=2
  · simpa only [Adaptive.reply,ite_eq_left pub,liftRel] using ask true q.2 s.1 PMF.pure
  by_cases key : q.1=0
  · simp only [Adaptive.reply,ite_eq_right pub,ite_eq_left key]
    by_cases ok : IBE.IsId p q.2 ∧ q.2∉s.1.targets
    · simp only [ok,ite_true]
      exact ask false q.2 {s.1 with keyed:=s.1.keyed++[q.2]}
        (fun h => PMF.pure (g.curve.encPoint (g.curve.smul a (readPoint g h))))
    · simp only [ok,ite_false];exact same
  simp only [Adaptive.reply,ite_eq_right pub,ite_eq_right key]
  cases e : IBE.parsePrivate q.2 with
  | none => exact same
  | some z =>
    rcases z with ⟨i,m,j,n⟩
    dsimp only
    by_cases ok : s.1.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧
        IBE.IsMsg p n ∧ m.length=n.length ∧ i∉s.1.keyed ∧ j∉s.1.keyed
    · simp only [ok,ite_true]
      exact ask false (if b then j else i) {s.1 with challenged:=true,targets:=[i,j]} (fun h => do
        let v ← Pairing.scalar g
        let x := g.smul2 v g.gen2
        let z := g.pair (readPoint g h) (g.smul2 v u)
        let k ← KDF.eval C.kdfParams C.kdf (g.encTwist x) (g.encGT z)
        let c ← Cipher.enc C.cipherParams C.cipher k (if b then n else m)
        return encodeTuple [g.encTwist x,c])
    · simp only [ok,ite_false];exact same

theorem indexed (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (idx : ℕ)
    (u : Pairing.TwistPoint) (a : ℕ) (A : Machine 3) (input : Word) :
    (A.runWith (Adaptive.reply P.val p C (hash P p (plain P)) b u a) input ({},[],[],[])).bind
      (fun z => (liftRel (packLog P idx) z.2).map (z.1,·)) =
    (BLSGroupROM.uniformScalar P).bind (fun β => A.runWith
      (Adaptive.reply P.val p C (hash P p (hidden P idx)) b u a) input ({},(β,[]),[],[])) := by
  let f := packLog P idx
  have eq := ProbOracleComp.runWith_simulation _ _ _ (lift_step P.val p C b u a _ _ f (hash_step P p idx))
    (A.machine.runOracle A.time input) ({},[],[],[])
  exact eq.trans (by simp [f,liftRel,packLog,pack,special,marks,PMF.bind_map,PMF.map_comp,
    Function.comp_def,Machine.runWith])

theorem public_run (P : CP) (p : IBE.Params) (C : Components) (b : Bool)
    (u : Pairing.TwistPoint) (a : ℕ) (A : Machine 3) (input : Word) :
    (A.runWith (Adaptive.reply P.val p C (hash P p (plain P)) b u a) input ({},[],[],[])).map
      (Prod.map id (Prod.map id (toROM P))) =
    A.runWith (challenger P.val p C b u a) input ({},empty) := by
  let f := fun s => PMF.pure (toROM P s)
  have localLaw (pub i s) :
      (hash P p (plain P) pub i s).bind (fun r => (f r.2).map (r.1,·)) =
        (f s).bind (hashPoint P.val p pub i) := by
    simpa [f,PMF.map,Prod.map,Function.comp_def] using projected P p pub i s
  have step (q s) :
      (Adaptive.reply P.val p C (hash P p (plain P)) b u a q s).map
        (Prod.map id (Prod.map id (toROM P))) =
      challenger P.val p C b u a q ((Prod.map id (toROM P)) s) := by
    have law := lift_step P.val p C b u a _ _ f localLaw q s
    rw [←Adaptive.public_reply]
    simpa [f,liftRel,PMF.map,Function.comp_def,Prod.map] using law
  exact ProbOracleComp.runWith_map_state _ _ _ step (A.machine.runOracle A.time input) _

theorem output (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (idx : ℕ) (A : Machine 3) :
    (privacyExp P.val p C b A).map Prod.fst =
      (setup P.val).bind fun k => (BLSGroupROM.uniformScalar P).bind fun β =>
        (A.runWith (Adaptive.reply P.val p C (hash P p (hidden P idx)) b k.1 k.2)
          (encodeTuple [IBE.paramsWord p,P.val.encTwist k.1]) ({},(β,[]),[],[])).map Prod.fst := by
  rw [privacyExp,PMF.map_bind]
  congr 1;funext k
  let input := encodeTuple [IBE.paramsWord p,P.val.encTwist k.1]
  rw [←public_run P p C b k.1 k.2 A,PMF.map_comp]
  have joint := congrArg (PMF.map Prod.fst) (indexed P p C b idx k.1 k.2 A input)
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.map_const] at joint
  have const {X : Type} (D : PMF X) (w : Word) : D.map (fun _ => w)=PMF.pure w := PMF.map_const ..
  simp_rw [const] at joint
  simpa only [PMF.map,Function.comp_def,Prod.map,id_eq,input] using joint

end Foundations.BonehFranklin.IndexPrivacy
