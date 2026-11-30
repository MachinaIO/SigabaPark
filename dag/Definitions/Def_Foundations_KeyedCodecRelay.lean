import Definitions.Def_Foundations_HashComposeMachineSwitch
import Definitions.Def_Foundations_KeyedMachineRelay

/-! # Forwarding a clocked hash-then-PRF query
A closed evaluator machine computes the encoded hash request. The
outer challenger supplies the answer and handles malformed queries through its codec. -/
namespace Foundations.KeyedCodecRelay
open SigabaNeo SigabaNeo.Tape Cslib HashComposeMachineView HashComposeMachineSwitch
open EncodedPRFForward (joined)
open KeyedMachineRelay (reduction)

theorem forward {M X Y : Type} (c : Codec M Y) (d : Codec X Y) (h : M → X)
    (e : W → W) (P : Machine) (A : Machine 1) (B L : ℕ)
    (he : ∀ q : W,q.length ≤ A.time → P.run q=PMF.pure (e q))
    (hb : ∀ q : W, q.length ≤ A.time → (e q).length ≤ B)
    (parse : ∀ q, d.decodeQuery (0,e q) = (c.decodeQuery (0,q)).map h)
    (rep : ∀ m y, c.encodeReply m y = d.encodeReply (h m) y)
    (size : ∀ z y, (d.encodeReply z y).length ≤ L)
    (x : W) (g : X → Y) :
    output c A x (g ∘ h) = output d (reduction P A B L) x g := by
  let O := d.wordOracle (fun z => (StateT.lift (PMF.pure (g z)) : StateT Unit PMF _))
  let V := c.wordOracle (fun m => (StateT.lift (PMF.pure (g (h m))) : StateT Unit PMF _))
  have law {Z : Type} (C : Codec Z Y) (v : Z → Y) (q : Fin 1 × W) (s : Unit) :
      (C.wordOracle (fun z => (StateT.lift (PMF.pure (v z)) : StateT Unit PMF _)) q s) =
      PMF.pure (((C.decodeQuery q).map (fun z => C.encodeReply z (v z))).getD [],s) := by
    cases hz : C.decodeQuery q <;> simp [OracleCodec.wordOracle,hz,StateT.lift,StateT.map,Functor.map]
    rfl
  have len (q : W) (s : Unit) (r : W × Unit) (hr : r ∈ (O (0,e q) s).support) :
      r.1.length ≤ L := by
    rw [show O (0,e q) s = _ from law d g _ s, PMF.mem_support_pure_iff] at hr
    subst r
    cases hz : d.decodeQuery (0,e q) with
    | none => simp [hz]
    | some z => simpa [hz] using size z (g z)
  have eq (q : Fin 1 × W) (s : Unit × Unit) :
      V q s.2 = ((joined O e) q s).map (fun r => (r.1,r.2.2)) := by
    rcases q with ⟨i,q⟩
    have : i=0 := Subsingleton.elim _ _
    subst i
    simp only [V,O,joined,law,PMF.pure_map,parse,Option.map_map,Function.comp_def,rep]
  have state := Relay.runWith_stateMap (joined O e) V Prod.snd eq
    (A.machine.runOracle A.time x) ((),())
  change A.runWith V x () = (A.runWith (joined O e) x ((),())).map _ at state
  change (A.runWith V x ()).map _ = ((reduction P A B L).runWith O x ()).map _
  rw [state,(KeyedMachineRelay.law P e A B L he hb O len x ()).2,PMF.map_comp]

end Foundations.KeyedCodecRelay
