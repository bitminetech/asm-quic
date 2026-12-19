import Proofs.QuicTPReadRISCV64Prologue
import Proofs.QuicTPReadLoop

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

structure LoopAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address)
    (wire : Wire) (q : Pending) : Prop where
  pc : At (a := a) l s off
  sp : HasWord s 2 (a.b.fp .linuxRV)
  conn : HasWord s 9 a.b.connection
  cursor : HasWord s 19 cur
  stop : HasWord s 20 a.b.stop
  seen : HasWord s 21 (mask q.seen)
  mem : LoopMemory .linuxRV a.b (bytes a a.initial) (bytes a s) cur wire q (saved a.initial)

theorem loopStart (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial t ∧
    LoopAt l a t 66 a.b.start (incomingWire a.b (bytes a a.initial)) {} := by
  obtain ⟨t,r,pc,words,sp,conn,cur,stop,seen⟩ := prologue e c
  exact ⟨t,r,pc,sp,conn,cur,stop,seen,.start e.geometry words⟩

end Quic.TPRead.RISCV64
