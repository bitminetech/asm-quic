import Proofs.QuicCheckEventARM64Store

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


set_option linter.unusedSimpArgs false

theorem go108 (h : Kept c s) (running : s.status = .Running) (pc : s.pc = atByte c.d.a.entry 108) :
    Route c s [ev c.d.a 108] (s.setPC (atByte c.d.a.entry 280)) := by
  refine quiet (i := 27) (op := .b 172) (by decide) pc running h rfl rfl ?_
  change s.setPC (s.pc + 172#64) = _
  rw [pc,atByte,BitVec.add_assoc];rfl

theorem go276 (h : Kept c s) (running : s.status = .Running) (pc : s.pc = atByte c.d.a.entry 276) :
    Route c s [ev c.d.a 276] (s.setPC (atByte c.d.a.entry 284)) := by
  refine quiet (i := 69) (op := .b 8) (by decide) pc running h rfl rfl ?_
  change s.setPC (s.pc + 8#64) = _
  rw [pc,atByte,BitVec.add_assoc];rfl

theorem go208 (h : Kept c s) (running : s.status = .Running) (pc : s.pc = atByte c.d.a.entry 208) :
    Route c s [ev c.d.a 208] (s.setPC (atByte c.d.a.entry 272)) := by
  refine quiet (i := 52) (op := .b 64) (by decide) pc running h rfl rfl ?_
  change s.setPC (s.pc + 64#64) = _
  rw [pc,atByte,BitVec.add_assoc];rfl

theorem go236 (h : Kept c s) (running : s.status = .Running) (pc : s.pc = atByte c.d.a.entry 236) :
    Route c s [ev c.d.a 236] (s.setPC (atByte c.d.a.entry 272)) := by
  refine quiet (i := 59) (op := .b 36) (by decide) pc running h rfl rfl ?_
  change s.setPC (s.pc + 36#64) = _
  rw [pc,atByte,BitVec.add_assoc];rfl

theorem go248 (h : Kept c s) (running : s.status = .Running) (pc : s.pc = atByte c.d.a.entry 248) :
    Route c s [ev c.d.a 248] (s.setPC (atByte c.d.a.entry 272)) := by
  refine quiet (i := 62) (op := .b 24) (by decide) pc running h rfl rfl ?_
  change s.setPC (s.pc + 24#64) = _
  rw [pc,atByte,BitVec.add_assoc];rfl

theorem go160 (h : Kept c s) (running : s.status = .Running) (pc : s.pc = atByte c.d.a.entry 160) :
    Route c s [ev c.d.a 160] (s.setPC (atByte c.d.a.entry 292)) := by
  refine quiet (i := 40) (op := .b 132) (by decide) pc running h rfl rfl ?_
  change s.setPC (s.pc + 132#64) = _
  rw [pc,atByte,BitVec.add_assoc];rfl

theorem go196 (h : Kept c s) (running : s.status = .Running) (pc : s.pc = atByte c.d.a.entry 196) :
    Route c s [ev c.d.a 196] (s.setPC (atByte c.d.a.entry 292)) := by
  refine quiet (i := 49) (op := .b 96) (by decide) pc running h rfl rfl ?_
  change s.setPC (s.pc + 96#64) = _
  rw [pc,atByte,BitVec.add_assoc];rfl

end Quic.CheckEvent.ARM64
