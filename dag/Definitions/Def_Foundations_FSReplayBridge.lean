import Definitions.Def_Foundations_FSClockedReplay
import Definitions.Def_Foundations_FSEavesdropSigning

/-! # Projecting clocked Fiat–Shamir signature experiments to the same table and signing log
The native replay stores fixed-length challenges and the stable experiment records raw
challenge words, signature values and private hash logs. Both project to the same word
table and the same list of signed messages for every adaptive clocked attacker. -/
namespace Foundations.FSReplayBridge
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming Probability OracleComp FSSignatureReplay
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction

abbrev Cache := List (Word × Word) × List Word
abbrev VCache (p : SigmaProtocol.Params) := List (Word × Challenge p) × List Word
def erase {p : SigmaProtocol.Params} (s : VCache p) : Cache :=
  (s.1.map (Prod.map id List.ofFn),s.2)
def forget (s : FiatShamirROMSigning.S) : Cache := (s.2.table,(s.1.map Prod.fst).reverse)
def words {p : SigmaProtocol.Params} (v : Sample p) : Word × Word × Word := (v.1,List.ofFn v.2.1,v.2.2)

noncomputable def honest {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (x : R.X) (y : R.Y) : PMF (Sample p) :=
  (Probability.PMF.uniformOfFintype (Challenge p)).bind fun c =>
    (honestGiven p I x y (List.ofFn c)).map fun tz => (tz.1,c,tz.2)

theorem honest_law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (x : R.X) (y : R.Y) : (honest p I x y).map words = convLaw p I x y := by
  simp [honest,convLaw,uniformWord,BitString.uniformList,words,PMF.bind_map,PMF.map_bind,PMF.map_comp,
    Function.comp_def]

noncomputable def plain (ps : Signature.Params) (p : SigmaProtocol.Params) (cap : ℕ)
    (C : PMF (Word × Word × Word)) (q : Fin 2 × Word) (s : Cache) : PMF (Word × Cache) :=
  if q.1=0 then
    if Signature.IsMsg ps q.2 then C.map fun (t,c,z) =>
      (encodeTuple [t,z],(coordinate q.2 t,c)::s.1,q.2::s.2)
    else PMF.pure ([],s)
  else if q.2.length ≤ cap then
    (memoize (fun _ => uniformWord p.chalLen) q.2 s.1).map fun r => (r.1,r.2,s.2)
  else PMF.pure ([],s)

theorem stable_step (ps : Signature.Params) (p : SigmaProtocol.Params) (cap : ℕ) (C : PMF (Word × Word × Word))
    (q : Fin 2 × Word) (s : FiatShamirROMSigning.S) :
    (FSEavesdropSigning.eavesdrop p ⟨cap,p.chalLen⟩ ps C q s).map (Prod.map id forget) =
      plain ps p cap C q (forget s) := by
  by_cases op : q.1=0
  · by_cases msg : Signature.IsMsg ps q.2 <;>
      simp [FSEavesdropSigning.eavesdrop,plain,op,msg,PMF.map_comp,Function.comp_def,forget,result,ROM.program,record]
  · by_cases ok : q.2.length ≤ cap <;>
      simp [FSEavesdropSigning.eavesdrop,plain,op,ROM.hash,ok,PMF.map_comp,Function.comp_def,forget,record]

theorem digest (p : SigmaProtocol.Params) (w : Word) (st : VCache p) :
    ((Crypto.Protocols.ROMSignature.oracle (Challenge p) w st.1).map
      (fun r => (List.ofFn r.1,(erase (r.2,st.2)).1))) =
    memoize (fun _ => uniformWord p.chalLen) w (erase st).1 := by
  exact @memoize_map Word (Challenge p) PMF _ instBEqOfDecidableEq _ _ Word Word _ _ (Function.Embedding.refl Word) List.ofFn
    (fun _ => Probability.PMF.uniformOfFintype (Challenge p)) (fun _ => uniformWord p.chalLen)
    (fun _ => rfl) w st.1

theorem typed_step (ps : Signature.Params) (p : SigmaProtocol.Params) (cap : ℕ) (D : PMF (Sample p))
    (q : Fin 2 × Word) (s : VCache p) :
    ((interpret (m := StateT (VCache p) PMF) (FSClockedReplay.freshHost ps p D) (FSClockedReplay.ask p cap q.1 q.2)).run s).map
      (Prod.map id erase) = plain ps p cap (D.map words) q (erase s) := by
  by_cases op : q.1=0
  · by_cases msg : Signature.IsMsg ps q.2 <;>
      simp [StateT.run,FSClockedReplay.ask,op,interpret_query,FSClockedReplay.freshHost,gameHandler,signer,msg,
        plain,recordGame,erase,words,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.map]
  · by_cases ok : q.2.length ≤ cap
    · have eq := congrArg (PMF.map fun r : Word × List (Word × Word) => (r.1,r.2,s.2)) (digest p q.2 s)
      simp only [FSClockedReplay.ask,op,ok,ite_false,ite_true,interpret_map,interpret_query,
        StateT.run_map,PMF.monad_map_eq_map,PMF.map_comp,plain]
      change PMF.map _ (D.bind (fun v => gameHandler (signer ps p) v (Sum.inr q.2) s)) = _
      simpa [gameHandler,PMF.map_comp,Function.comp_def,erase] using eq
    · simp [FSClockedReplay.ask,op,ok,plain,interpret_pure,PMF.pure_map]

/-- The full output, programmed cache and signed-message log agree, including malformed hash
inputs. The native signature game may now use its fresh sample law to obtain the forking bound. -/
theorem execution (ps : Signature.Params) (p : SigmaProtocol.Params) (cap : ℕ) (D : PMF (Sample p))
    (A : Machine 2) (input : Word) :
    (A.runWith (FSEavesdropSigning.eavesdrop p ⟨cap,p.chalLen⟩ ps (D.map words)) input ([],empty)).map
      (Prod.map id forget) =
    (A.runWith (fun q => interpret (FSClockedReplay.freshHost ps p D) (FSClockedReplay.ask p cap q.1 q.2))
      input ([],[])).map (Prod.map id erase) := by
  exact (ProbOracleComp.runWith_map_state _ _ forget (stable_step ps p cap _) _ _).trans
    (ProbOracleComp.runWith_map_state _ _ erase (typed_step ps p cap D) (A.machine.runOracle A.time input) ([],[])).symm

end Foundations.FSReplayBridge
