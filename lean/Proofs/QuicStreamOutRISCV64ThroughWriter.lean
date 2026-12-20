import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64WriterBack

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {layout : WriterMap .linuxRV}

def dispatchLog (b : Buffers) (log : WriterLog) : List (Observation WriterLog) :=
  (setupWriterLog b).map Observation.step ++ [.nested .frame log]

theorem throughWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (src : Selected l a m q job sel s)
    (data : DataView .linuxRV a.b (bytes a a.initial) m q) (count : job.count < 2^64) :
    ∃ tag t log, Route engine .linuxRV a.b (writerChild a layout ring)
        (dispatchLog a.b log) s t ∧
      WriterObserved a layout ring q job log ∧
      cost (writerCost .linuxRV) (dispatchLog a.b log) ≤ 24*a.b.q.arena + 8*job.count + 625 ∧
      Dispatched l a q job sel tag (frameResult a.b (bytes a a.initial) q job) t := by
  obtain ⟨tag,v,pre,h,path,scope⟩ := prepareWriter e z src data
  obtain ⟨t,log,run,obs,bound,post⟩ := h.run e z data count
  refine ⟨tag,t,log,(Route.block path scope).append run,obs,?_,pre.back e data h post⟩
  have size : (setupWriterLog a.b).length = 19 := rfl
  rw [dispatchLog,costAppend,costSteps,size]
  change 19 + (writerCost .linuxRV log + 0) ≤ _
  omega

end Quic.StreamOut.RISCV64
