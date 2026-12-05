import Definitions.Def_Foundations_GQExtractCost
import Definitions.Def_Foundations_SigmaPacket

/-! # Compiling a rejecting guard around a Sigma machine
The guard may inspect any fixed-width projection of the input. Its one-bit
answer selects between the original machine and a fixed rejection message.
The circuit works with a randomized continuation of arbitrary output width. -/
namespace Foundations.SigmaGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib GQTape GQCost MerkleBounds
open ShamirRoot RSAHashStages RSAHashWires

noncomputable def gated (ks : List ℕ) (arg : Expr) (test accept : Stage) (bad : List Bool) : Stage :=
  let sizes := 1::ks
  seq (save ks arg test) (branch (bytes sizes)
    (seq (route sizes (.drop 3 .input)) accept) (route sizes (.literal bad)))

theorem run_gated (ks : List ℕ) (arg : Expr) (test accept : Stage) (bad : List Bool)
    (ws : List (List Bool)) (hs : ws.map List.length=ks) (b : Bool)
    (h : test.M.run (eval id (encodeTuple ws) ws arg)=PMF.pure [b]) :
    (gated ks arg test accept bad).M.run (encodeTuple ws) =
      if b then accept.M.run (encodeTuple ws) else PMF.pure bad := by
  have hl : ([b]::ws).map List.length=1::ks := by simp [hs]
  have hlen := enc_len ([b]::ws)
  rw [hl] at hlen
  rw [gated,followed _ _ _ _ (save_run ks arg test ws [b] hs h),branch_run _ _ _ _ hlen]
  have flag : hd (encodeTuple ([b]::ws)).tail=b := rfl
  rw [flag]
  cases b with
  | false => simpa [eval] using route_run (1::ks) (.literal bad) ([false]::ws) hl
  | true =>
    have drop := route_run (1::ks) (.drop 3 .input) ([true]::ws) hl
    change (seq _ accept).M.run _ = accept.M.run _
    apply followed _ _ _ _ drop

theorem poly_bound {ι : Type} {z : ι → ℕ} (ks : ι → List ℕ) (arg : ι → Expr)
    (test accept : ι → Stage) (bad : ι → List Bool)
    (hs : Poly z (fun i => bytes (ks i))) (hw : Poly z (fun i => width (bytes (ks i)) (ks i) (arg i)))
    (ht : Poly z (fun i => (test i).bound)) (ha : Poly z (fun i => (accept i).bound))
    (hb : Poly z (fun i => (bad i).length)) :
    Poly z (fun i => (gated (ks i) (arg i) (test i) (accept i) (bad i)).bound) := by
  have hsz : Poly z (fun i => bytes (1::ks i)) :=
    (hs.add (MerkleBounds.const 3)).of_le (fun i => by simp [bytes];omega)
  have hdrop : Poly z (fun i => width (bytes (1::ks i)) (1::ks i) (.drop 3 .input)) :=
    hsz.of_le (fun i => by simp [width])
  exact sqStage (sv ks arg test hs hw ht)
    (GQExtractCost.branchP hsz (sqStage (rt _ _ hsz hdrop) ha) (rt _ _ hsz hb))

end Foundations.SigmaGate
