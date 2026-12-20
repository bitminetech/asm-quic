import Proofs.QuicStreamOut
import Proofs.QuicStreamOutCells
import Proofs.QuicStreamOutReadWord

namespace Quic.StreamOut

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt subvalid)

inductive Action where
  | skip
  | clear
  | gate
  deriving DecidableEq

def Control.check (c : Control) (flags : UInt64) (room : Nat) : Action :=
  if flags.toBitVec &&& c.bit.toBitVec = 0 then .skip
  else if c = .credit ∧ flags.toBitVec &&& 256 ≠ 0 then .clear
  else if room < c.reserve then .skip else .gate

def emitControl (q : Source) (s : State) (c : Control) : State :=
  {s.clear c.bit with
    gate := nextGate s.gate
    packet := controlPacket q s c
    wire := s.wire ++ c.encode q}

theorem hasMask (s : State) (m : UInt64) :
    s.has m = decide (s.flags.toBitVec &&& m.toBitVec ≠ 0) := by
  unfold State.has
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,decide_eq_true_eq]
  exact not_congr (show s.flags &&& m = 0 ↔ s.flags.toBitVec &&& m.toBitVec = 0 from
    ⟨fun h => congrArg UInt64.toBitVec h, fun h => UInt64.eq_of_toBitVec_eq h⟩)

theorem controlDecision (q : Source) (s : State) (c : Control) :
    control q s c = match c.check s.flags (s.room q) with
      | .skip => s
      | .clear => s.clear c.bit
      | .gate => if MayElicit.allowed {s.gate with needsReference := 1} then emitControl q s c else s := by
  unfold control Control.check
  rw [hasMask,hasMask,show (256 : UInt64).toBitVec = (256 : Address) from rfl]
  by_cases pending : s.flags.toBitVec &&& c.bit.toBitVec = 0
  · simp [pending]
  have test : (!decide (s.flags.toBitVec &&& c.bit.toBitVec ≠ 0)) = false := by
    rw [decide_eq_true pending]; rfl
  rw [test,if_neg (by decide : ¬false = true),if_neg pending]
  simp only [decide_eq_true_eq]
  by_cases done : c = .credit ∧ s.flags.toBitVec &&& 256 ≠ 0
  · rw [if_pos done,if_pos done]
  rw [if_neg done,if_neg done]
  by_cases small : s.room q < c.reserve
  · simp [small,Nat.not_le_of_lt small]
  · simp [small,Nat.le_of_not_gt small,emitControl]

theorem Control.admission {c : Control} {flags : UInt64} {room : Nat}
    (go : c.check flags room = .gate) :
    flags.toBitVec &&& c.bit.toBitVec ≠ 0 ∧
    (c = .credit → flags.toBitVec &&& 256 = 0) ∧ c.reserve ≤ room := by
  unfold check at go
  split at go
  · contradiction
  next bit =>
    split at go
    · contradiction
    next rx =>
      split at go
      · contradiction
      next fit => exact ⟨bit,fun eq => Classical.byContradiction (fun h => rx ⟨eq,h⟩),Nat.le_of_not_gt fit⟩

namespace Registered

def Buffers.atByte (b : Buffers) (n : Nat) := b.cursor + BitVec.ofNat 64 n
def Buffers.limit (b : Buffers) := b.atByte b.q.room

variable {p : Profile} {b : Buffers} {m t : Bytes} {xs : List (Nat × Address)}

theorem roomSub {n : Nat} (le : n ≤ b.q.room) :
    b.limit - b.atByte n = BitVec.ofNat 64 (b.q.room - n) := by
  rw [Buffers.limit,Buffers.atByte,Buffers.atByte]
  rw [show b.q.room = b.q.room - n + n from (Nat.sub_add_cancel le).symm,
    BitVec.ofNat_add,Nat.add_sub_cancel,BitVec.add_comm (BitVec.ofNat 64 (b.q.room - n)),
    ← BitVec.add_assoc,BitVec.add_comm (b.cursor + BitVec.ofNat 64 n),BitVec.add_sub_cancel]

theorem roomNat {n : Nat} (le : n ≤ b.q.room) :
    (b.limit - b.atByte n).toNat = b.q.room - n := by
  rw [roomSub le,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := b.q.roomBound;omega)]

theorem Geometry.flagRange (g : Geometry p b) :
    Quic.HeapFree.Registered.inside b.state (b.stream+48) 8 ∧
    (b.stream+48).toNat%8 = 0 := by
  have addr : (b.stream + 48).toNat = b.stream.toNat + 48 :=
    Quic.HeapAlloc.Registered.offset_nat g.slot (d := 48) (w := 8) (by change 48+8 ≤ 352;decide) (by decide)
  have := g.aligned b.stream (by simp)
  exact ⟨g.streamRead (i := 48) (by decide),by omega⟩

theorem Installed.flags (bank : Installed p b m t xs) (g : Geometry p b)
    {word : Word} (fields : Inputs b word)
    (initial : word (b.stream+48) = wordAt m (b.stream+48)) :
    wordAt t (b.stream+48) = b.flags.toBitVec :=
  (sameWord g.state g.flagRange.1 (fun _ => bank.state g)).trans
    (initial.symm.trans fields.streamFlags)

end Registered
end Quic.StreamOut
