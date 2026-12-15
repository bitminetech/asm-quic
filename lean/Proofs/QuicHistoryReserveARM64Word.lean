import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Store

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem loadPair (base : Address) (s : State) (b d e : BitVec 5) (o : Address)
    (fst : s.mem.canRead (reg s b + o) 8 = true)
    (snd : s.mem.canRead ((reg s b + o) + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr d) (.gpr e) (.Offset (.gpr b) o)) s =
      (set (set s d (s.mem.read64 (reg s b + o))) e (s.mem.read64 ((reg s b + o) + 8#64))).advancePC := by
  simp only [reg,HeapAlloc.ARM64.reg,State.readReg64,beq_iff_eq] at fst snd
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,MemWidth.bytes,State.readReg64,
    fst,snd,State.writeReg,reg,HeapAlloc.ARM64.reg,set]

theorem loadWord (base : Address) (s : State) (b d : BitVec 5) (o : Address)
    (fst : s.mem.canRead (reg s b + o) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) o)) s =
      (set s d (s.mem.read64 (reg s b + o))).advancePC := by
  simp only [reg,HeapAlloc.ARM64.reg,State.readReg64,beq_iff_eq] at fst
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,MemWidth.bytes,State.readReg64,
    fst,State.writeReg,reg,HeapAlloc.ARM64.reg,set]

theorem storePair (base : Address) (s : State) (b d e : BitVec 5) (o : Address)
    (fst : s.mem.canWrite (reg s b + o) 8 = true)
    (snd : s.mem.canWrite ((reg s b + o) + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr d) (.gpr e) (.Offset (.gpr b) o)) s =
      (s.setMem ((s.mem.write64 (reg s b + o) (reg s d)).write64 ((reg s b + o) + 8#64) (reg s e))).advancePC := by
  simp only [reg,HeapAlloc.ARM64.reg,State.readReg64,beq_iff_eq] at fst snd
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,MemWidth.bytes,State.readReg64,
    fst,snd,State.writeReg,reg,HeapAlloc.ARM64.reg,set]

theorem storeWord (base : Address) (s : State) (b d : BitVec 5) (o : Address)
    (fst : s.mem.canWrite (reg s b + o) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) o)) s =
      (s.setMem (s.mem.write64 (reg s b + o) (reg s d))).advancePC := by
  simp only [reg,HeapAlloc.ARM64.reg,State.readReg64,beq_iff_eq] at fst
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,MemWidth.bytes,State.readReg64,
    fst,State.writeReg,reg,HeapAlloc.ARM64.reg,set]


end Quic.HistoryReserve.ARM64
