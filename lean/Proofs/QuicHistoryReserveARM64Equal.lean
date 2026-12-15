import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Entry
import Proofs.QuicHistoryReserveARM64First
import Proofs.QuicHistoryReserveARM64ReleaseBlock
import Proofs.QuicHistoryReserveARM64AllocBlock
import Proofs.QuicHistoryReserveARM64Choose
import Proofs.QuicHistoryReserveARM64Cycle
import Proofs.QuicHistoryReserveARM64Finish
import Proofs.QuicHistoryReserveARM64Count
import Proofs.QuicHistoryReserveARM64Guard
import Proofs.QuicHistoryReserveARM64Init
import Proofs.QuicHistoryReserveARM64Next
import Proofs.QuicHistoryReserveARM64Found
import Proofs.QuicHistoryReserveARM64Older
import Proofs.QuicHistoryReserveARM64Pressure
import Proofs.QuicHistoryReserveARM64Acquired
import Proofs.QuicHistoryReserveARM64Answer

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}


theorem advanceBlock {q q' : Phase} {data data' : Bytes} {part : Part}
    (edge : Move c.d.l q data part q' data') (h : Invariant c q data s) :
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

noncomputable def simulation (os : OS) : Simulation (model os) where
  invariant := Invariant
  events := events os
  path := Route
  empty := fun _ s => .done s
  append := fun h k => .append h k
  advance := fun h => Route.first h
  checked := fun h => h
  initial := fun _ => ⟨rfl,rfl⟩
  step := fun h inv => advanceBlock h inv
  terminal := fun h => terminal h

theorem linux_equal : LinuxExpected :=
  (simulation .linux).equal ⟨HeapAlloc.ARM64.linux_equal,HeapFree.ARM64.linux_equal⟩

theorem macos_equal : MacosExpected :=
  (simulation .macos).equal ⟨HeapAlloc.ARM64.macos_equal,HeapFree.ARM64.macos_equal⟩

theorem windows_equal : WindowsExpected :=
  (simulation .windows).equal ⟨HeapAlloc.ARM64.windows_equal,HeapFree.ARM64.windows_equal⟩

end Quic.HistoryReserve.ARM64
