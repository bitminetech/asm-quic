import Proofs.QuicAppFrames
import Proofs.QuicAppFramesReport
import Proofs.QuicAppFramesReadWord

namespace Quic.AppFrames

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt subvalid)

def Control.pendingBit (c : Control) (flags : UInt64) (pending : Bool) : Bool :=
  if c = .retire then pending else decide (flags.toBitVec &&& c.mask.toBitVec ≠ 0)

def Control.check (c : Control) (flags : UInt64) (pending : Bool) (room : Nat) : Bool :=
  c.pendingBit flags pending && decide (c.reserve ≤ room)

theorem Control.requested_eq (c : Control) (s : State) :
    c.requested s = c.pendingBit s.flags s.pending := by
  unfold requested pendingBit
  split
  · rfl
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,decide_eq_true_eq]
  exact not_congr (show s.flags &&& c.mask = 0 ↔ s.flags.toBitVec &&& c.mask.toBitVec = 0 from
    ⟨fun h => congrArg UInt64.toBitVec h,fun h => UInt64.eq_of_toBitVec_eq h⟩)

def emitControl (q : Request) (s : State) (c : Control) : State :=
  {s with flags := s.flags &&& (~~~c.mask)
          pending := if c = .retire then false else s.pending
          gate := c.gate s
          packet := c.packet q s
          wire := s.wire ++ c.encode q}

theorem controlDecision (q : Request) (s : State) (c : Control) :
    control q s c =
      if c.check s.flags s.pending (s.room q) then
        if MayElicit.allowed {s.gate with needsReference := c.need} then emitControl q s c else s
      else s := by
  simp only [control,Control.requested_eq,Control.check,Bool.and_eq_true,decide_eq_true_eq,emitControl]
  by_cases want : c.pendingBit s.flags s.pending = true
  · by_cases room : c.reserve ≤ s.room q <;> simp [want,room]
  · simp [want]

theorem Control.admission {c : Control} {flags : UInt64} {pending : Bool} {room : Nat}
    (go : c.check flags pending room = true) :
    c.pendingBit flags pending = true ∧ c.reserve ≤ room := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using go

namespace Registered

variable {p : Profile} {b : Buffers} {m t : Bytes} {xs : List (Nat × Address)}

def retireWord (q : Request) (pending : Bool) : Address :=
  if pending then q.sequence.toBitVec else 0xffffffffffffffff

theorem retireAbsent (q : Request) (pending : Bool) :
    retireWord q pending = 0xffffffffffffffff ↔ pending = false := by
  cases pending
  · exact iff_of_true rfl rfl
  simp only [retireWord,if_true,Bool.true_eq_false,iff_false]
  intro h
  have eq := congrArg BitVec.toNat h
  change q.sequence.toNat = 18446744073709551615 at eq
  have := q.seqBound
  omega

theorem roomSub {n : Nat} (le : n ≤ b.q.room) :
    b.atByte b.q.room - b.atByte n = BitVec.ofNat 64 (b.q.room - n) := by
  rw [Buffers.atByte,Buffers.atByte]
  rw [show b.q.room = b.q.room - n + n from (Nat.sub_add_cancel le).symm,
    BitVec.ofNat_add,Nat.add_sub_cancel,BitVec.add_comm (BitVec.ofNat 64 (b.q.room - n)),
    ← BitVec.add_assoc,BitVec.add_comm (b.cursor + BitVec.ofNat 64 n),BitVec.add_sub_cancel]

theorem roomNat {n : Nat} (le : n ≤ b.q.room) :
    (b.atByte b.q.room - b.atByte n).toNat = b.q.room - n := by
  rw [roomSub le,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := b.q.roomBound;omega)]

/-- The equality test remains valid when the last output byte has the
    maximum address and the one-past-end pointer is zero. -/
theorem noRoom {n : Nat} (le : n ≤ b.q.room) :
    b.atByte n = b.atByte b.q.room ↔ b.q.room - n < 1 := by
  constructor
  · intro same
    rw [← roomNat le,same,BitVec.sub_self]
    decide
  · intro empty
    rw [show n = b.q.room by omega]

theorem Geometry.connectionAligned (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 2520)
    (aligned : d%8 = 0) : (b.connection + BitVec.ofNat 64 d).toNat%8 = 0 := by
  have addr : (b.connection + BitVec.ofNat 64 d).toNat = b.connection.toNat + d :=
    Quic.HeapAlloc.Registered.offset_nat (r := ⟨b.connection,2520⟩)
      (subvalid g.state g.connRange) fit (by decide)
  rw [addr,g.connection_nat,Nat.add_mod,aligned,Nat.add_mod b.arena.toNat b.connOffset,
    g.aligned b.arena (by simp),g.connAlign]

theorem Installed.connectionWord (bank : Installed p b m t xs) (g : Geometry p b)
    {d : Nat} (fit : d+8 ≤ 2520) :
    wordAt t (b.connection + BitVec.ofNat 64 d) = wordAt m (b.connection + BitVec.ofNat 64 d) :=
  sameWord g.state (g.connectionRead fit) (fun _ => bank.state g)

end Registered
end Quic.AppFrames
