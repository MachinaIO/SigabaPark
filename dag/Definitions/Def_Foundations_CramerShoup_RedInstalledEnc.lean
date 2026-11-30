import Definitions.Def_Foundations_CramerShoup_RedExchangeStep

/-! # Encryption on the installed AE forwarding channel -/
namespace Foundations.CSM.InstalledEnc
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace QueryState CramerShoup
variable (C : Comp)

theorem run {U : Type} (host : Fin 2 × Word → StateT U PMF Word) (t : ℕ) (s : Data) (q : Word) (u : U)
    (hs : QueryState.Fits C s) (hd : C.pC.msgLens = C.p.msgLens) :
    Installed.oracle RedTables.ae C t host (0,q) (packet true s,u) =
      (host (0,LogOracle.clip C q) u).map fun r =>
        let out := ForwardRoutine.reply C true s (LogOracle.clip C q) r.1
        (out.1,out.2,r.2) := by
  let x := LogOracle.clip C q
  let m := EncArgs.mark s (CPACipher.lorPair C.pC false x)
  let st := packet true s
  let c := encodeTuple [m,st]
  have hq := LogOracle.length_clip C q
  change x.length < Nb C at hq
  have hm := LocalEncrypt.mark_bound C s (CPACipher.lorPair C.pC false x) hs
  change m.length ≤ 300*Sz C at hm
  have hst := QueryState.size C true s hs
  change st.length ≤ 600*Sz C at hst
  have lim : CommitQuery.limit C (Te C) = Te C := by unfold CommitQuery.limit; apply Nat.min_eq_left; unfold nn Nb Sz; omega
  have prep := ForwardEnc.run C true s x hs hq hd
  have pos : 1 ≤ Sz C := by unfold Sz; omega
  have E := ExchangeStep.external C host 0 false (ForwardEnc.prepare C true) (machine C ReturnEnc.code)
    (inspectCap C) (Te C) q st u (PMF.pure ()) (fun _ => x) (fun _ => c) (by rw [PMF.pure_map]; exact prep)
    (by intro _ _; constructor; unfold nn; omega; simp [c,encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega)
  change Physical.exchangeO C host 0 false (ForwardEnc.prepare C true) (machine C ReturnEnc.code) (inspectCap C) (Te C) q st u = _
  rw [E,PMF.pure_bind,← PMF.bind_pure_comp]
  apply congrArg; funext r; rcases r with ⟨a,u'⟩
  let a' := a.take (Te C)
  have ha : a'.length ≤ Sz C := (List.length_take_le ..).trans (by unfold Sz; omega)
  have h := ReturnEnc.run C true s m a' hs hm ha
  have ⟨h₁,h₂⟩ := EncRoutine.fits_output C true s m a' hs hm ha
  rw [lim]
  change (((machine C ReturnEnc.code).run (encodeTuple [a',m,st])).map (Physical.unpack C false)).map _ = _
  rw [h,PMF.pure_map,PMF.pure_map]
  unfold Physical.unpack; rw [if_neg (by decide : ¬ false = true),TotalReturn.pair_id C _ _ h₁ h₂]
  rfl

end Foundations.CSM.InstalledEnc
