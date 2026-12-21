import Expected.QuicStreamTellRoomCall
import Expected.QuicStreamTellRISCV64Platform
import Requirements.QuicRoomRISCV64Equal

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Room.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def roomRaw (_l : Load .linuxRV) (s t : RAMMachine) : Prop :=
  (Room.RISCV64.retireSteps 12).run s = .ok true t

abbrev RoomCall (l : Load .linuxRV) (ctx : Room.RISCV64.Context)
    (s : RAMMachine) (es : List Room.Registered.TraceEvent) (t : RAMMachine) :=
  RoomRun Room.RISCV64.registered l ⟨ctx,s⟩ es ⟨ctx,t⟩

def roomWitness (a : Invocation) (s t : RAMMachine) (es : RoomLog) : Prop :=
  ∃ (i : Fin 5) (ctx : Room.RISCV64.Context), RoomCall (a.calls (roomSite .linuxRV i)) ctx s es t ∧
    Room.RISCV64.registered.publicKey (a.calls (roomSite .linuxRV i)) ⟨ctx,s⟩ =
      roomKey .linuxRV a.b a.calls i

def roomChildren (a : Invocation) (rest : Children RAMMachine) :=
  withRoom rest (roomRaw (a.calls (roomSite .linuxRV 0))) (roomWitness a)

end Quic.StreamTell.RISCV64
