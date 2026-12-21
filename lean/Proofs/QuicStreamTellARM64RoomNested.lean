import Proofs.QuicStreamTellARM64RoomRun
import Expected.QuicStreamTellARM64RoomCall
import Proofs.QuicRoomARM64

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Room.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {i : Fin 5} {es : RoomLog}

theorem roomEntry (e : Loaded l a) (j : Fin 5) :
    (a.calls (roomSite os.profile j)).actualEntry = a.b.child .room := by
  have loc := e.located.child (roomSite os.profile j)
  rw [roomSites] at loc
  exact loc.symm

theorem roomNested (e : Loaded l a) (rest : Children Arm64.State)
    (atCall : engine.pc s = some (a.b.child .room))
    (call : RoomCall (a.calls (roomSite os.profile i)) s es t)
    (key : (Room.ARM64.registered (roomOS os)).publicKey (roomLoad (a.calls (roomSite os.profile i))) s = roomKey os.profile a.b a.calls i) :
    Route engine os.profile a.b (roomChildren a rest) [.nested .room (.inl es)] s t := by
  have usedRoom : used os.profile .room := by
    exact List.mem_map.mpr ⟨callSite (roomSite os.profile i),List.get_mem _ _,roomSites _ _⟩
  have ran : roomRaw (a.calls (roomSite os.profile i)) s t := by cases os <;> exact call.ran.1
  have raw : roomRaw (a.calls (roomSite os.profile 0)) s t := by
    unfold roomRaw at ran ⊢
    rw [roomEntry e i] at ran
    rw [roomEntry e 0]
    exact ran
  exact .call .room usedRoom atCall raw ⟨i,call,key⟩ (fun _ second => roomUnique raw second)

theorem roomPaired {b : Invocation os} {s' t' : Arm64.State} {es' : RoomLog}
    (left : RoomCall (a.calls (roomSite os.profile i)) s es t)
    (right : RoomCall (b.calls (roomSite os.profile i)) s' es' t')
    (same : a.b = b.b) (links : a.calls = b.calls)
    (one : (Room.ARM64.registered (roomOS os)).publicKey (roomLoad (a.calls (roomSite os.profile i))) s = roomKey os.profile a.b a.calls i)
    (two : (Room.ARM64.registered (roomOS os)).publicKey (roomLoad (b.calls (roomSite os.profile i))) s' = roomKey os.profile b.b b.calls i) :
    es = es' := by
  rw [← links] at right two
  rw [← same] at two
  exact (left.paired right (roomEqual os) (one.trans two.symm)).1

end Quic.StreamTell.ARM64
