import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Entry
import Proofs.QuicHistoryReserveX86First
import Proofs.QuicHistoryReserveX86ReleaseBlock
import Proofs.QuicHistoryReserveX86AllocBlock
import Proofs.QuicHistoryReserveX86Choose
import Proofs.QuicHistoryReserveX86Cycle
import Proofs.QuicHistoryReserveX86Finish
import Proofs.QuicHistoryReserveX86Count
import Proofs.QuicHistoryReserveX86Guard
import Proofs.QuicHistoryReserveX86Init
import Proofs.QuicHistoryReserveX86Next
import Proofs.QuicHistoryReserveX86Found
import Proofs.QuicHistoryReserveX86Older
import Proofs.QuicHistoryReserveX86Pressure
import Proofs.QuicHistoryReserveX86Acquired
import Proofs.QuicHistoryReserveX86Answer

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}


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
  (simulation .linux).equal ⟨HeapAlloc.X86_64.linux_equal,HeapFree.X86_64.linux_equal⟩

theorem macos_equal : MacosExpected :=
  (simulation .macos).equal ⟨HeapAlloc.X86_64.macos_equal,HeapFree.X86_64.macos_equal⟩

theorem windows_equal : WindowsExpected :=
  (simulation .windows).equal ⟨HeapAlloc.X86_64.windows_equal,HeapFree.X86_64.windows_equal⟩

end Quic.HistoryReserve.X86_64
