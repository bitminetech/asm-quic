import Proofs.QuicStreamTellRISCV64RoomRun
import Expected.QuicStreamTellRISCV64RoomCall
import Proofs.QuicRoomRISCV64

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



variable {l : Load .linuxRV} {s t u : RAMMachine}


variable {a : Invocation} {i : Fin 5} {es : RoomLog}

theorem roomEntry (e : Loaded l a) (j : Fin 5) :
    (a.calls (roomSite .linuxRV j)).actualEntry = a.b.child .room := by
  have loc := e.located.child (roomSite .linuxRV j)
  rw [roomSites] at loc
  exact loc.symm

theorem roomNested {ctx : Room.RISCV64.Context} (_e : Loaded l a) (rest : Children RAMMachine)
    (atCall : engine.pc s = some (a.b.child .room))
    (call : RoomCall (a.calls (roomSite .linuxRV i)) ctx s es t)
    (key : Room.RISCV64.registered.publicKey (a.calls (roomSite .linuxRV i)) ⟨ctx,s⟩ = roomKey .linuxRV a.b a.calls i) :
    Route engine .linuxRV a.b (roomChildren a rest) [.nested .room (.inl es)] s t := by
  have usedRoom : used .linuxRV .room := by
    exact List.mem_map.mpr ⟨callSite (roomSite .linuxRV i),List.get_mem _ _,roomSites _ _⟩
  have ran : roomRaw (a.calls (roomSite .linuxRV i)) s t := call.ran.2.1
  have raw : roomRaw (a.calls (roomSite .linuxRV 0)) s t := by
    exact ran
  exact .call .room usedRoom atCall raw ⟨i,ctx,call,key⟩ (fun _ second => roomUnique raw second)

theorem roomPaired {b : Invocation} {ctx ctx₂ : Room.RISCV64.Context} {s' t' : RAMMachine} {es' : RoomLog}
    (left : RoomCall (a.calls (roomSite .linuxRV i)) ctx s es t)
    (right : RoomCall (b.calls (roomSite .linuxRV i)) ctx₂ s' es' t')
    (same : a.b = b.b) (links : a.calls = b.calls)
    (one : Room.RISCV64.registered.publicKey (a.calls (roomSite .linuxRV i)) ⟨ctx,s⟩ = roomKey .linuxRV a.b a.calls i)
    (two : Room.RISCV64.registered.publicKey (b.calls (roomSite .linuxRV i)) ⟨ctx₂,s'⟩ = roomKey .linuxRV b.b b.calls i) :
    es = es' := by
  rw [← links] at right two
  rw [← same] at two
  exact (left.paired right Room.RISCV64.linux_equal (one.trans two.symm)).1

end Quic.StreamTell.RISCV64
