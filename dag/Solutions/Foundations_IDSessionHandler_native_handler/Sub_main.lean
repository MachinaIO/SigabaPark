import Definitions.Def_Foundations_IDSessionHandler

open SigabaNeo Cslib Foundations Foundations.IDSessionHandler
open Foundations.IDContinuationTapes (W)

/-- Input is the original query and persistent state. Both directions use the native tape frame encoding, with an explicit limit on external answer bits. -/
theorem solution {ops : ℕ} {τ : Type} (M D P : Machine) (hd : D.tapes≤M.tapes) (hp : P.tapes≤M.tapes)
    (op : Fin ops) (T S lim : ℕ) (q st : W) (hq : q.length≤T) (hs : st.length≤S)
    (req : Option W) (dec : D.run (encodeTuple [q,st])=PMF.pure (IDRequestRoute.optionWord req))
    (O : Fin ops × W → StateT τ PMF W) :
    Relay.FwdRuns O (machine M D P hd hp op T S lim) (Inline.layout q [] st)
      (fun t => (serve P op lim q st req O t).map fun a => (Inline.layout q a.1.1 a.1.2,a.2)) := by
  exact runs M D P hd hp op T S lim q st hq hs req dec O
