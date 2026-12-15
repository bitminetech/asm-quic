import Proofs.QuicOnCloseARM64Branch

namespace Quic.OnClose.ARM64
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
open Quic.Lookup.ARM64 (reg)
open Quic.HeapAlloc.ARM64 (addCarry)
set_option linter.unusedSimpArgs false
variable (c)

theorem loadWord (base : Address) (s : State) (b d : BitVec 5) (o : Address)
    (fst : s.mem.canRead (reg s b + o) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) o)) s =
      set s d (s.mem.read64 (reg s b + o)) := by
  simp only [reg,State.readReg64,beq_iff_eq] at fst
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,MemWidth.bytes,State.readReg64,
    fst,State.writeReg,reg,set]

theorem storeWord (base : Address) (s : State) (b d : BitVec 5) (o : Address)
    (fst : s.mem.canWrite (reg s b + o) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) o)) s =
      (s.setMem (s.mem.write64 (reg s b + o) (reg s d))).advancePC := by
  simp only [reg,State.readReg64,beq_iff_eq] at fst
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,MemWidth.bytes,State.readReg64,
    fst,State.writeReg,reg,set]

theorem stateFit (yes : c.d.d.v.answer ≠ 0) :
    Within ⟨c.d.conn+8,8⟩ c.d.d.b.ram := by
  have fit := (slotFit c.d yes).1
  simp only [Within,Region.Valid,Data.targetSlot] at fit ⊢
  have loc := disp (base := c.d.conn) (n := 8) (by omega)
  change (c.d.conn+8).toNat = c.d.conn.toNat+8 at loc
  omega

theorem stateValue (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    t.mem.read64 (c.d.conn+8) = c.d.selected.state := by
  rw [(after c h).read64 _ (c.loans.quietWord (stateFit c yes))]
  exact (congrArg Fields.state (c.values.2.2 yes)).symm

end Quic.OnClose.ARM64
