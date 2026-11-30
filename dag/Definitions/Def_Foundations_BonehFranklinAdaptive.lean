import Definitions.Def_Foundations_BonehFranklin
import Definitions.Def_Foundations_BLSGroupROM

/-!
# Adaptive marked-oracle hybrid for Boneh–Franklin privacy

The three adversary channels share a cache containing a private mark and
scalar for each allowed identity. A public DBDH exponent shifts the scalar
on marked entries. Projection forgets these witnesses and keeps both query
logs. The experiment still has the master secret and processes extraction
and challenge queries normally. This hybrid precedes aborting on a marked
extraction or an unmarked target, as in Exercise 15.5.
-/
namespace Foundations.BonehFranklin.Adaptive
open SigabaNeo Cslib ROM Pairing
abbrev CP := Certified.Params
abbrev Cache (P : CP) := BLSGroupROM.Cache P × List Word × List Word

def project (P : CP) (β : Fin P.val.q) (s : Cache P) : ROM.State :=
  ⟨BLSGroupROM.publicTable P β s.1,s.2.1,s.2.2⟩

theorem groupLaw (P : CP) : BLSGroupROM.groupLaw P = (Pairing.scalar P.val).map P.val.g1 := by
  unfold BLSGroupROM.groupLaw BLSGroupROM.uniformScalar Pairing.scalar DLog.GroupDesc.expLaw
  rw [PMF.map_comp]
  change (Probability.PMF.uniformOfFintype (Fin P.val.q)).map _ =
    (Probability.PMF.uniformOfFintype (Fin (P.val.q-1+1))).map _
  have h := (Params.primes_of_check P.property.1).2.pos
  let F := P.val.g1
  have aux (q : ℕ) (hq : 0<q) [NeZero q] :
      (Probability.PMF.uniformOfFintype (Fin q)).map (fun i => F i.val) =
      (Probability.PMF.uniformOfFintype (Fin (q-1+1))).map (fun i => F i.val) := by
    cases q with
    | zero => omega
    | succ q => rfl
  exact aux _ h

noncomputable def markedHash (P : CP) (β : Fin P.val.q) (μ : PMF Bool) (p : IBE.Params)
    (pub : Bool) (i : Word) (s : Cache P) : PMF (Word × Cache P) :=
  let logs := if pub then (s.2.1,i::s.2.2) else (i::s.2.1,s.2.2)
  if IBE.IsId p i then
    (memoize (fun _ => BLSGroupROM.privateLaw P μ) i s.1).map
      fun r => (BLSGroupROM.reveal P β r.1,r.2,logs)
  else PMF.pure ([],s.1,logs)

theorem hash_projection (P : CP) (β : Fin P.val.q) (μ : PMF Bool) (p : IBE.Params)
    (pub : Bool) (i : Word) (s : Cache P) :
    (markedHash P β μ p pub i s).map (Prod.map id (project P β)) =
      hashPoint P.val p pub i (project P β s) := by
  have sim := memoize_map (Function.Embedding.refl Word) (BLSGroupROM.reveal P β)
    (fun _ : Word => BLSGroupROM.privateLaw P μ) (fun _ => (Pairing.scalar P.val).map P.val.g1)
    (fun _ => ((BLSGroupROM.fresh_masked P β μ).trans (groupLaw P)).symm) i s.1
  have obs : (memoize (fun _ => BLSGroupROM.privateLaw P μ) i s.1).map
      (fun r => (BLSGroupROM.reveal P β r.1,BLSGroupROM.publicTable P β r.2)) =
      memoize (fun _ => (Pairing.scalar P.val).map P.val.g1) i (BLSGroupROM.publicTable P β s.1) := sim
  by_cases hi : IBE.IsId p i
  · let t := ROM.record pub (project P β s) i
    have he := congrArg (fun d : PMF (Word × Table) =>
      d.map (fun r => (r.1,{t with table := r.2}))) obs
    cases pub <;> simpa only [markedHash,hashPoint,hi,ite_true,ite_false,PMF.map_comp,
      t,ROM.record,project,Bool.false_eq_true,Function.comp_def,Prod.map_apply,id_eq] using he
  · cases pub <;> simp [markedHash,hashPoint,hi,project,ROM.record]
/-- Public work after the hash lookup, parameterized by the cache type. -/
noncomputable def reply {σ : Type} (g : P) (p : IBE.Params) (C : Components)
    (hash : Bool → Word → σ → PMF (Word × σ)) (b : Bool)
    (u : Pairing.TwistPoint) (a : ℕ) (q : Fin 3 × Word)
    (s : IBE.GameState × σ) : PMF (Word × IBE.GameState × σ) :=
  let ask := fun (pub : Bool) (i : Word) (next : IBE.GameState) (k : Word → PMF Word) =>
    (hash pub i s.2).bind fun r => (k r.1).map (fun w => (w,next,r.2))
  if q.1 = 2 then ask true q.2 s.1 PMF.pure
  else if q.1 = 0 then
    if IBE.IsId p q.2 ∧ q.2 ∉ s.1.targets then
      ask false q.2 {s.1 with keyed := s.1.keyed ++ [q.2]} (fun h =>
        PMF.pure (g.curve.encPoint (g.curve.smul a (readPoint g h))))
    else PMF.pure ([],s)
  else match IBE.parsePrivate q.2 with
    | some (i,m,j,n) =>
      if s.1.challenged = false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧
          IBE.IsMsg p n ∧ m.length=n.length ∧ i ∉ s.1.keyed ∧ j ∉ s.1.keyed then
        ask false (if b then j else i) {s.1 with challenged := true,targets := [i,j]} (fun h => do
          let v ← Pairing.scalar g
          let w := g.smul2 v g.gen2
          let z := g.pair (readPoint g h) (g.smul2 v u)
          let k ← KDF.eval C.kdfParams C.kdf (g.encTwist w) (g.encGT z)
          let c ← Cipher.enc C.cipherParams C.cipher k (if b then n else m)
          return encodeTuple [g.encTwist w,c])
      else PMF.pure ([],s)
    | none => PMF.pure ([],s)

theorem public_reply (g : P) (p : IBE.Params) (C : Components) (b : Bool) (u a q s) :
    reply g p C (hashPoint g p) b u a q s = challenger g p C b u a q s := by
  by_cases hp : q.1 = 2
  · simp [reply,challenger,hp,ROM.liftGame,PMF.map,Function.comp_def]
  by_cases hk : q.1 = 0
  · simp only [reply,challenger,ite_eq_right hp,ite_eq_left hk]
    split <;> rename_i hi <;> simp [hi,extract,StateT.bind,StateT.pure,StateT.map,Functor.map,PMF.map,PMF.bind_bind,Function.comp_def]
  simp only [reply,challenger,hp,hk,ite_false]
  cases he : IBE.parsePrivate q.2 with
  | none => rfl
  | some v =>
    rcases v with ⟨i,m,j,n⟩
    dsimp only
    split <;> simp [encrypt,PMF.map,PMF.bind_bind,Function.comp_def]
def view (P : CP) (β : Fin P.val.q) := Prod.map (id : IBE.GameState → _) (project P β)

theorem step (P : CP) (β : Fin P.val.q) (μ : PMF Bool) (p : IBE.Params)
    (C : Components) (b : Bool) (u a q s) :
    (reply P.val p C (markedHash P β μ p) b u a q s).map (Prod.map id (view P β)) =
      challenger P.val p C b u a q (view P β s) := by
  rw [← public_reply]
  have ask (pub : Bool) (i : Word) (next : IBE.GameState) (k : Word → PMF Word) :
      ((markedHash P β μ p pub i s.2).bind fun r => (k r.1).map (fun w => (w,next,r.2))).map
        (Prod.map id (view P β)) =
      (hashPoint P.val p pub i (project P β s.2)).bind fun r => (k r.1).map (fun w => (w,next,r.2)) := by
    rw [← hash_projection P β μ,PMF.map_bind,PMF.bind_map]
    simp only [PMF.map_comp];rfl
  by_cases hp : q.1 = 2
  · simpa only [reply,ite_eq_left hp,view,Prod.map_fst,Prod.map_snd,id_eq] using ask true q.2 s.1 PMF.pure
  by_cases hk : q.1 = 0
  · simp only [reply,ite_eq_right hp,ite_eq_left hk,view,Prod.map_fst,Prod.map_snd,id_eq]
    split <;> rename_i hi <;> simp only [hi,not_false_eq_true,true_and,ite_true,ite_false] <;> first | exact PMF.pure_map .. | (rw [← hash_projection P β μ,PMF.map_bind,PMF.bind_map]; simp only [PMF.map_comp];rfl)
  simp only [reply,hp,hk,ite_false,view,Prod.map_fst,Prod.map_snd,id_eq]
  cases he : IBE.parsePrivate q.2 with
  | none => exact PMF.pure_map ..
  | some v =>
    rcases v with ⟨i,m,j,n⟩
    dsimp only
    split <;> rename_i hi <;> simp only [hi,not_false_eq_true,true_and,ite_true,ite_false] <;> first | exact PMF.pure_map .. | (rw [← hash_projection P β μ,PMF.map_bind,PMF.bind_map]; simp only [PMF.map_comp];rfl)
noncomputable def experiment (P : CP) (β : Fin P.val.q) (μ : PMF Bool) (p : IBE.Params)
    (C : Components) (b : Bool) (A : Machine 3) :=
  (setup P.val).bind fun k =>
    A.runWith (reply P.val p C (markedHash P β μ p) b k.1 k.2)
      (encodeTuple [IBE.paramsWord p,P.val.encTwist k.1]) ({},([],[],[]))

theorem adaptive (P : CP) (β : Fin P.val.q) (μ : PMF Bool) (p : IBE.Params)
    (C : Components) (b : Bool) (A : Machine 3) :
    (experiment P β μ p C b A).map (Prod.map id (view P β)) = privacyExp P.val p C b A := by
  rw [experiment,privacyExp,PMF.map_bind]
  congr 1
  funext k
  exact ProbOracleComp.runWith_map_state _ _ (view P β) (step P β μ p C b k.1 k.2)
    (A.machine.runOracle A.time _) _

end Foundations.BonehFranklin.Adaptive
