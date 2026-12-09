import Definitions.Def_Foundations_BonehFranklinKDFHybrid

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.KDFHybrid
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing ROM
open RSAHashStages RSAHashWires ShamirRoot

theorem solution (P : CP) (p : IBE.Params) (C : Components) (H k : ℕ)
    (ix : Function.Injective (X P)) (iy : Function.Injective (Y P))
    (wd : KDF.WellDefined (params P H k) C.kdf) (bit fake : Bool) (A : Machine 3)
    (env : PMF (ℕ × (Word → Word))) :
    ((KDF.challenge (params P H k) C.kdf fake).bind (format P H k).M.run).bind
        (onTicket P p C bit A env) =
      (BLSGroupROM.uniformScalar P).bind (fun u => (BLSGroupROM.uniformScalar P).bind (fun v =>
        (if fake then uniformWord k else KDF.eval (params P H k) C.kdf (X P u) (Y P v)).bind
          (fun key => env.bind (fun s => trial P.val p C s.1 s.2 bit A (X P u) key)))) := by
  apply Foundations.BonehFranklin.KDFHybrid.kdf_game <;> assumption
