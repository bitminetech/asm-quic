import Proofs.QuicFrameCloseRISCV64Finish
import Expected.QuicFrameCloseRISCV64Machine
import Proofs.QuicFrameCloseBaseline
noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem total (e : Loaded load a) (v : DecoderLease a) (d : DrainLease a) :
    ∃ t es, Completed machine a t es ∧ predicted a es := by
  obtain ⟨s,run,ready⟩ := to_decoder e
  have start : Route engine .linuxRV a.b (children a)
      ((entryLog a.b).map Observation.step) a.initial s :=
    .block run (entryLogScope e)
  obtain ⟨u,decoded,held,pc,fields,bound⟩ := runDecoder e v ready (coverageChecked)
  have next : u.regs.get? .PC = some (address (buffers a).entry 40) := by
    exact pc
  obtain ⟨xs,t,rest,done,pred,limit⟩ := finish e d held next fields
  exact ⟨t,history a xs,
    ⟨(start.append decoded).append rest,done.pc,
      ⟨done.status,done.view.connection e.geometry⟩,
      done.frame.2,done.abi,historyCost bound limit⟩,xs,pred,rfl⟩

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) predicted deterministic
  · intro l a h
    exact ⟨h.1.geometry,h.1.input⟩
  · intro l a h
    exact total h.1 h.2.1 h.2.2
  · intro l a es l' b fs _ _ x y ptr pub
    exact sameHistory ptr pub x y

theorem linux_equal : LinuxExpected := verified

end Quic.FrameClose.RISCV64
