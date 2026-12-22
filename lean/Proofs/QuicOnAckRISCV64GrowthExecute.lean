import Expected.QuicOnAckRISCV64GrowthExecute
import Proofs.QuicOnAckRISCV64GrowthCore

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt}

open CCAckedRFC.RISCV64 (expectedTrace Fetched NormalReturn referenceMemory LoadedEntry)
theorem growthUniqueReturn {t u : RAMMachine} {b : Buffers}
    (h : growthRaw b s t) (k : growthRaw b s u) : t = u := by
  obtain ⟨_,stopped,path⟩ := h
  obtain ⟨_,done,run⟩ := k
  exact growthUnique path run stopped done

theorem AtGrowth.execute {origin : RAMMachine} (h : AtGrowth (origin := origin) a m slots row s) (e : Loaded l a) (code : GrowthImage a) :
    ∃ t, growthRaw a.b s t ∧ GrowthRun a s (expectedTrace (h.context e code)) t ∧
      NormalReturn (h.context e code) t ∧ t.mem = referenceMemory (h.context e code) ∧
      (expectedTrace (h.context e code)).length ≤ 803 := by
  have ready := h.entry e code
  have core : Quic.Baseline.Equal CCAckedRFC.RISCV64.linkedRequirements := CCAckedRFC.RISCV64.linux_equal
  have total : CCAckedRFC.RISCV64.LoadedContract := core.callingConvention.2.1
  let c := h.context e code
  obtain ⟨t,run,mem,abi,_,bound⟩ := total _ c ready
  exact ⟨t,⟨_,growthStops c,run⟩,⟨c,rfl,rfl,rfl,rfl,rfl,rfl,ready,rfl,run⟩,abi,mem,
    Nat.le_trans bound (by decide)⟩

end Quic.OnAck.RISCV64
