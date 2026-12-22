import Expected.QuicFrameAckPair
import Expected.QuicFrameAckPairImages
import Expected.QuicFrameAckRISCV64SingleGrant
import Expected.QuicFrameAckRISCV64SpaceRun
import Expected.QuicV2RISCV64Baseline
import Requirements.QuicVlenRISCV64

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg)
open Quic.FrameAck.Registered
open Quic.V2.RISCV64 (Guest slot)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
variable {a : Invocation} {s t : RAMMachine} {i n : Nat}

def pairSaved (s : RAMMachine) (i : Nat) : Address :=
  [reg s .x1,reg s .x8,reg s .x9,reg s .x18,reg s .x19,reg s .x20,reg s .x21,reg s .x22,reg s .x23,reg s .x24,reg s .x25,reg s .x26,reg s .x27][i]!

def pairGuest (a : Invocation) (s : RAMMachine) : Guest :=
  ⟨a.calls (PairCall.site .linuxRV),s,childSP .linuxRV a.b,a.b.slot .linuxRV,
    arg .linuxRV a.b 16,arg .linuxRV a.b 24,pairSaved s,a.physical,
    PairCall.loan .linuxRV a.b a.executable,reg s .mstatus,0x0013⟩

end Quic.FrameAck.RISCV64
