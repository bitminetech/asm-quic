import Proofs.QuicPTOPeriodUncappedRISCV64Baseline
import Proofs.QuicOnLossTimerRISCV64SpaceChild
import Expected.QuicOnLossTimerRISCV64PeriodEnv
import Proofs.QuicOnLossTimerPeriodGeometry
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {x : Address}

structure PeriodStart (a : Invocation) (x : Address) (s : RAMMachine) : Prop where
  framed : Framed a s
  pc : s.regs.get? .PC = some (a.b.child .period)
  link : s.regs.get? .x1 = some (a.b.resume .linuxRV 5)
  sp : s.regs.get? .x2 = some (a.b.fp .linuxRV)
  conn : s.regs.get? .x10 = some a.b.connection
  arg : s.regs.get? .x11 = some (a.b.work .linuxRV)
  out : s.regs.get? .x12 = some (a.b.work .linuxRV + 8)
  index : mappedBytes (mapping a s) (a.b.work .linuxRV) 8 = x

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

theorem PeriodStart.image (h : PeriodStart a x s) (e : Loaded load a) :
    readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  let v := a.b.entry + BitVec.ofNat 64 i
  have area : (a.b.code .linuxRV).Contains v := region_hit e.geometry.code hi
  have fixed := h.framed.1.ram _ (e.protectedCode _ (.inl area))
  rw [← e.wrapper i hi]
  change mappedRead a.physical s v = mappedRead a.physical a.initial v
  unfold mappedRead
  rw [fixed]

end Quic.OnLossTimer.RISCV64
