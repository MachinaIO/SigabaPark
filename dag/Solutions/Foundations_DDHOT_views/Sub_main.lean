import Definitions.Def_Foundations_Impl_DDHOT_Hybrid

open SigabaNeo Cslib Foundations Foundations.DDHOT

theorem solution (P : DLog.ZpParams) (secBits t : ℕ) (I : Impl OT.sig)
    (h : Laws P secBits t I) (σ i j : Bool) :
    OT.senderView (params secBits t) I [i] [j] σ =
      (uniformWord (2*t)).bind (fun s => (uniformWord t).map fun r =>
        encodeTuple [[i], [j], s, request P (pair P σ (scalar P (s.take t)) (scalar P r))]) ∧
    OT.receiverView (params secBits t) I [i] [j] σ =
      (uniformWord (2*t)).bind (fun s => (uniformWord t).map fun r =>
        let δ := scalar P (s.take t)
        let β := scalar P (s.drop t)
        encodeTuple [encBit σ, r, elt P δ, hybridReply P σ i j (scalar P r) β (δ * β)]) :=
  views_eq P secBits t I h σ i j
