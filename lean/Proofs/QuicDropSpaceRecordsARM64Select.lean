import Proofs.QuicDropSpaceRecordsARM64Flags

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

theorem compareSpace (h : Seen c d i s) (pc : s.pc = addr c.a.b.base 27) :
    ∃ t, Route c.a.b s (selectSpace c.a.b) t ∧ Seen c d i t ∧
      t.pc = addr c.a.b.base (if packetSpace (info d c.a.r i) = c.a.q.space then 30 else 12) := by
  let b := c.a.b
  let row := info d c.a.r i
  have text := h.mem.permits.image
  let s28 := (set s 9 (w (packetSpace row))).setPC (addr b.base 28)
  have e27 : Route b s [.fetch (addr b.base 27)] s28 := by
    refine tick (n := 27) (s := s) (i := .bitfield .W64 .UBFM (.gpr 9) (.gpr 22) 16 23) (by decide) text h.running pc
      (by decide +kernel) rfl ?_
    rw [unpack,h.x22]
    have val : w (info d c.a.r i) >>> (16 : Nat) &&& 255 = w (packetSpace row) :=
      spaceMask (n := row) (readBound d (c.a.r.infoOffset i))
    rw [val]
    exact advanceEq (b := b) (n := 27) pc
  let flags := (AddWithCarry64 (w (packetSpace row)) (~~~w c.a.q.space) true).2
  let s29 := (s28.setPState flags).setPC (addr b.base 29)
  have e28 : Route b s28 [.fetch (addr b.base 28)] s29 := by
    refine tick (n := 28) (s := s28) (i := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 20) .LSL 0) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    rw [compareAt,show reg s28 20 = w c.a.q.space from h.x20]
    exact advanceEq (b := b) (n := 28) rfl
  let s30 := s29.setPC (addr b.base (if packetSpace row = c.a.q.space then 30 else 12))
  have e29 : Route b s29 [.fetch (addr b.base 29)] s30 := by
    refine tick (n := 29) (s := s29) (i := .bCond .NE (-68)) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    change (if !flags.z then s29.setPC (s29.pc+(-68)) else s29.advancePC) = _
    have z : flags.z = decide (packetSpace row = c.a.q.space) := sameSpace _ _ c.valid.layout.spaceBound
    rw [z,show s29.pc = addr b.base 29 from rfl,advanceEq (b := b) (n := 29) (s := s29) rfl]
    by_cases eq : packetSpace row = c.a.q.space <;> simp [s30,eq,addr,BitVec.add_assoc]

  exact ⟨s30,e27.append (e28.append (e29)),⟨⟨⟨⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩,h.x19,h.x20,h.x27⟩,h.idx⟩,h.x0,h.x22⟩,rfl⟩

end Quic.DropSpaceRecords.ARM64
