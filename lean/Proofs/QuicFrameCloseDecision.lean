import Proofs.QuicFrameCloseDrainInputs
import Expected.QuicFrameCloseDisclosure

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m orig : Bytes}

theorem Public.drain (h : Public p b m orig) :
    publicDrain p b m = publicDrain p b orig := by
  simp only [publicDrain,h.now,h.smooth,h.variance,h.delay,h.lifecycle]

theorem decoderChoice (g : Geometry p b) (a : Agrees b orig)
    {status : Option Address} (r : Decoded p b orig m status) :
    (status = some 2 ∧ reasonBounds b orig = none ∧ peerCode b.app (packetBytes b orig) = none) ∨
    ∃ (next : Nat) (n : Address), status = some 0 ∧ reasonBounds b orig = some (next,n) ∧
      next ≤ b.stop ∧ wordAt m ((b.args p).slot 3) = BitVec.ofNat 64 next ∧
      wordAt m ((b.args p).slot 2) = n ∧
      peerCode b.app (packetBytes b orig) =
        (if n.toNat ≤ b.stop-next then some (wordAt m (b.peer p)) else none) := by
  rw [← decode b.app _ b.first b.stop (wireLength g orig) a.tag]
  unfold Decoded parse at r
  unfold reasonBounds
  cases ans : V3.reference b.first (packetBytes b orig) with
  | error err =>
    rw [ans] at r
    exact .inl ⟨r.2,rfl,rfl⟩
  | ok pair =>
    obtain ⟨vs,next⟩ := pair
    rw [ans] at r
    obtain ⟨len,le,ok,pub⟩ := r
    have words : ∃ x y n, vs = [x,y,n] := by
      match vs with
      | [x,y,n] => exact ⟨x,y,n,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
    obtain ⟨x,y,n,rfl⟩ := words
    refine .inr ⟨next,n,ok,rfl,le,pub 3 (by simp),pub 2 (by simp),?_⟩
    have choice : wordAt m (b.peer p) = if b.app then y else x := by
      rw [peerSlot,indexOfError]
      cases b.app
      · exact pub 0 (by simp)
      · exact pub 1 (by simp)
    rw [choice]
    rfl

theorem spaceLeft (g : Geometry p b) {next : Nat} (le : next ≤ b.stop) :
    (BitVec.ofNat 64 b.stop - BitVec.ofNat 64 next).toNat = b.stop-next := by
  have cap := g.cap
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];simp only [BitVec.toNat_ofNat];omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem fails {orig : Bytes} (bad : peerCode b.app (packetBytes b orig) = none) :
    (outcome b orig).1 = 2 := by
  unfold outcome
  rw [rejects _ bad]

theorem succeeds {orig : Bytes} {code : Address} (ok : peerCode b.app (packetBytes b orig) = some code) :
    (outcome b orig).1 = 0 := by
  unfold outcome
  rw [accepts _ ok]

end Quic.FrameClose.Registered
