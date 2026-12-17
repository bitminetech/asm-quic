import Proofs.QuicStreamNewRISCV64Complete

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem precise_return {es : List Event} (e : Loaded load a)
    (w : Completed machine.model load a es t) :
    Done a (result a.input.layout (original a) (request a)) t := by
  obtain ⟨u,start,call⟩ := enter e
  obtain ⟨v,allocation,post,inside,limit⟩ := execute_allocator e call
  obtain ⟨z,finish,done,ending⟩ := finish_path e post
  have path := (start.append allocation).append finish
  have same := (first_return (t := z) (fs := _) e w
    ⟨path.forget,done.pc⟩).2
  exact same.symm ▸ done

end Quic.StreamNew.RISCV64
