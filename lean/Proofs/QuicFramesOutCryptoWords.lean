import Proofs.QuicFramesOutGateWords

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt subvalid)

variable {p : Profile} {b : Buffers} {orig m t : Bytes} {q : State}
    {slots : List (Nat × Address)} {d : Nat} {word current : Word}

theorem DataView.cryptoField (h : DataView p b orig m q) (g : Geometry p b)
    (view : Views word orig) (bank : Installed p b m t slots) (now : Views current t)
    (atOffset : d = 368 ∨ d = 376) :
    current (b.sprec + BitVec.ofNat 64 d) = word (b.sprec + BitVec.ofNat 64 d) := by
  have hit := g.spaceRead (i := d) (by omega)
  rw [now _ (subvalid g.state hit),bank.arenaWord g hit]
  rw [Buffers.sprec,BitVec.add_assoc,← BitVec.ofNat_add]
  have := g.space
  apply h.fixed g view (by omega)
  intro x
  cases x <;> simp only [Field.index] <;> omega

structure CryptoWords (b : Buffers) (w : Word) (q : State) : Prop where
  sent : w (b.sprec+384) = q.sent.toBitVec
  size : w (b.sprec+376) = BitVec.ofNat 64 b.cryptoSize
  offset : w (b.sprec+368) = BitVec.ofNat 64 b.cryptoOffset

theorem DataView.cryptoWords (h : DataView p b orig m q) (g : Geometry p b)
    (fields : Inputs b word) (view : Views word orig) (bank : Installed p b m t slots)
    (now : Views current t) : CryptoWords b current q := by
  have hit := Field.valid g .crypto
  refine ⟨(now _ (subvalid g.state hit)).trans ((bank.arenaWord g hit).trans h.cryptoSent),?_,?_⟩
  · rw [← fields.cryptoSize,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact h.cryptoField g view bank now (d := 376) (.inr rfl)
  · rw [← fields.crypto,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact h.cryptoField g view bank now (d := 368) (.inl rfl)

theorem cryptoSmall (b : Buffers) : b.cryptoSize < 2^64 :=
  Nat.lt_trans b.cryptoBound (by decide)

end Quic.FramesOut.Registered
