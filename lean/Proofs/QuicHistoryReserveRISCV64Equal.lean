import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Entry
import Proofs.QuicHistoryReserveRISCV64First
import Proofs.QuicHistoryReserveRISCV64ReleaseBlock
import Proofs.QuicHistoryReserveRISCV64AllocBlock
import Proofs.QuicHistoryReserveRISCV64Choose
import Proofs.QuicHistoryReserveRISCV64Cycle
import Proofs.QuicHistoryReserveRISCV64Finish
import Proofs.QuicHistoryReserveRISCV64Count
import Proofs.QuicHistoryReserveRISCV64Guard
import Proofs.QuicHistoryReserveRISCV64Init
import Proofs.QuicHistoryReserveRISCV64Next
import Proofs.QuicHistoryReserveRISCV64Found
import Proofs.QuicHistoryReserveRISCV64Older
import Proofs.QuicHistoryReserveRISCV64Pressure
import Proofs.QuicHistoryReserveRISCV64Acquired
import Proofs.QuicHistoryReserveRISCV64Answer
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)


theorem advanceBlock {q q' : Phase} {data data' : Bytes} {part : Part}
    (edge : Move c.g.d.l q data part q' data') (h : Invariant c q data s) :
    Reaches c s part q' data' := by
  cases edge with
  | zero z => exact zero z h
  | nonzero nz => exact nonzero nz h
  | large big => exact large big h
  | bounded small => exact bounded small h
  | room fits => exact room fits h
  | full tight => exact full tight h
  | init => exact initRing h
  | next hi skip => exact nextSlot hi skip h
  | endRing empty => exact endRing empty h
  | found hi yes => exact found hi yes h
  | older hi before small => exact older hi before small h
  | endHistory hit skip => exact endHistory hit skip h
  | cutoff hit hi ge small skip => exact atCutoff hit hi ge small skip h
  | keep small fits => exact keep small fits h
  | grow small need => exact grow small need h
  | allocate small => exact allocateBlock small h
  | missed no => exact missed no h
  | acquired ok => exact acquiredBlock ok h
  | skip plan eq => exact skipCopy plan eq h
  | move plan ne => exact needCopy plan ne h
  | setup => exact setupCopy h
  | copy plan hi => exact copyRecord plan hi h
  | finish _ => exact finishCopy h
  | publish hd hc => exact publishBlock hd hc h
  | release ok => exact releaseBlock ok h
  | success => exact success h
  | failure => exact failure h

noncomputable def simulation : Simulation (model) where
  invariant := Invariant
  events := events
  path := Route
  empty := fun _ s => .done s
  append := fun h k => .append h k
  advance := fun h => Route.first h
  checked := fun h => h
  initial := fun _ => ⟨rfl,rfl⟩
  step := fun h inv => advanceBlock h inv
  terminal := fun h => terminal h

theorem linux_equal : LinuxExpected :=
  (simulation).equal ⟨HeapAlloc.RISCV64.linux_equal,HeapFree.RISCV64.linux_equal⟩
end Quic.HistoryReserve.RVBody
