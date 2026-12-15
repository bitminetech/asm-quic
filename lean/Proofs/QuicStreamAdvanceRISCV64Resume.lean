import Proofs.QuicStreamAdvanceRISCV64Effect
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}


theorem Scratch.restored {t : RAMMachine} {q : R.ScalarInputs} (regs : R.ScalarRegisters q t) :
    Scratch t := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [regs.cursor,regs.cap,regs.count,regs.first,regs.next,regs.source,Option.isSome_some]

theorem resume (e : Loaded l a) (srv : Services a d) (ctl : Control a s)
    (entry : R.LoadedEntry d ⟨removeContext a d s, inputs a d s⟩)
    (cap : (R.capacity (removeContext a d s)).toNat = 6)
    (idx : (R.index (removeContext a d s)).toNat = 0) :
    ∃ t, R.Traced (removeContext a d s) (R.callTrace (removeContext a d s)) s t ∧
      t.regs.get? .PC = some (Remove.returnPC d) ∧ Scratch t ∧ Control a t ∧
      stateBytes (bytes a t) (buffers a) = RangesRemove.byteAfter
        (stateBytes (bytes a s) (buffers a)) (ranges (streamKey a)) 0 6 := by
  obtain ⟨t,run,ended,mem⟩ := Quic.RangesRemove.RISCV64.call_traced _ _ entry.core
  have eq := tableResult e srv mem entry.extent cap idx
  have frameOk : MemoryFrame (buffers a).stateRegion.Contains (bytes a s) (bytes a t) :=
    removeFrame e.geometry (tableFit a) eq
  obtain ⟨q,regs⟩ := ended.registers
  refine ⟨t,run,ended.pc,Scratch.restored regs,?_,removeState e.geometry (tableFit a) eq⟩
  refine ⟨removal_frame ctl ended.live,?_,ctl.memory.trans (frameOk.weaken (fun _ => Or.inl)),
    ctl.saved.stateWrite e.geometry frameOk⟩
  have sp := ended.live.1 .x2 (by simp [ScratchRegister])
  exact sp.symm.trans ctl.sp

end Quic.StreamAdvance.RISCV64
