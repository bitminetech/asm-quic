import Proofs.QuicCheckEventARM64Prepare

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
open Quic.Vget.ARM64 (compareFlags compareCarry)
theorem compareImm (base : Address) (s : State) (a : BitVec 5) (b : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr a) b false) s =
      tested s (reg s a) (b.zeroExtend 64) := by
  simp [tested,reg,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.writeReg64,
    RegFile.write, compareFlags,State.readReg]

end Quic.CheckEvent.ARM64
