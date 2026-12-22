import Expected.QuicOnAckRISCV64SampleExecute
import Proofs.QuicOnAckRISCV64SampleWrites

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

variable {slots : List (Nat × Address)} {v w : Address}

open RTTSample.RISCV64 (expectedTrace Fetched NormalReturn referenceMemory LoadedEntry)
theorem sampleUniqueReturn {t u : RAMMachine} {b : Buffers}
    (h : sampleRaw b s t) (k : sampleRaw b s u) : t = u := by
  obtain ⟨_,stopped,path⟩ := h
  obtain ⟨_,done,run⟩ := k
  exact sampleUnique path run stopped done

theorem AtSample.execute (h : AtSample a m slots v w s) (e : Loaded l a) (code : SampleImage a) :
    ∃ t, sampleRaw a.b s t ∧ SampleRun a s (expectedTrace (h.context e code)) t ∧
      NormalReturn (h.context e code) t ∧ t.mem = referenceMemory (h.context e code) ∧
      RetainsRegs s t ∧ (expectedTrace (h.context e code)).length ≤ 56 := by
  have ready := h.entry e code
  have core : Quic.Baseline.Equal RTTSample.RISCV64.linkedRequirements := RTTSample.RISCV64.linux_equal
  have total : RTTSample.RISCV64.LoadedContract := core.callingConvention.2.1
  let c := h.context e code
  obtain ⟨t,run,mem,abi,_,bound⟩ := total _ c ready
  obtain ⟨u,kept,run',_⟩ := RTTSample.RISCV64.contractKeeping c
  have same := sampleUnique run run' (sampleStops c) (sampleStops c)
  subst u
  exact ⟨t,⟨_,sampleStops c,run⟩,⟨c,rfl,rfl,rfl,ready,rfl,run⟩,abi,mem,kept,
    Nat.le_trans bound (by decide)⟩

end Quic.OnAck.RISCV64
