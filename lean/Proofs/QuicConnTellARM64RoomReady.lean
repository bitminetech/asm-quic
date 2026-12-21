import Proofs.QuicConnTellRoomData
import Proofs.QuicConnTellARM64RoomNested
import Expected.QuicConnTellARM64RoomImage
import Proofs.QuicConnTellCalls
import Proofs.QuicConnTellARM64Frame

namespace Quic.ConnTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.Room.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {i : Fin 3} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

structure AtRoom (a : Invocation os) (s : Arm64.State) (i : Fin 3) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.child .room
  actions : s.readReg64 .x0 = a.b.actions
  reserved : s.readReg64 .x1 = a.b.reserve
  out : s.readReg64 .x2 = cell os.profile a.b (sharedOffset os.profile)
  sp : s.sp = childSP os.profile a.b
  link : s.readReg64 .lr = continuation (a.calls (roomSite os.profile i))

theorem roomLoadEntry (l : Load os.profile) : (roomLoad l).actualEntry = l.actualEntry :=
  by cases os <;> rfl

theorem roomLoadCall (l : Load os.profile) : (roomLoad l).actualCall = l.actualCall :=
  by cases os <;> rfl

theorem callBytes (os : OS) : os.profile.callLength = 4 := by cases os <;> rfl

theorem roomTarget (l : Load os.profile) : continuation l = (roomLoad l).actualCall + 4 := by
  rw [roomLoadCall,continuation,callBytes]
  rfl

theorem AtRoom.key (k : AtRoom a s i) (e : Loaded l a) :
    (Room.ARM64.registered (roomOS os)).publicKey (roomLoad (a.calls (roomSite os.profile i))) s =
      roomKey os.profile a.b a.calls i := by
  simp only [Room.ARM64.registered,roomKey,k.actions,k.reserved,k.out,k.sp,roomTarget,
    roomLoadEntry,roomEntry e]

theorem AtRoom.image (k : AtRoom a s i) (z : RoomImage a) :
    Room.ARM64.HasImage (a.b.child .room) s.mem := by
  apply z.image _ _ (MemoryFrame.perm k.frame)
  intro v hit
  have eq := k.frame.outside _ (z.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

variable {q : Request} {state : Quic.ConnTell.Cursor}

theorem AtRoom.words (k : AtRoom a s i) (g : Geometry os.profile a.b)
    (data : RoomData os.profile a.b (bytes s.mem) q state) :
    (Room.ARM64.size s).toNat = a.b.capacity ∧
    (Room.ARM64.count s).toNat = state.count ∧
    (Room.ARM64.reserve s).toNat = q.reserve ∧
    s.mem.read64 (s.readReg64 .x0 + 8) = 24 := by
  have h0 : a.b.actions.toNat + 8 ≤ 2^64 :=
    subvalid g.list (by simpa using g.headerRead (d := 0) (by decide))
  have h8 : (a.b.actions + 8).toNat + 8 ≤ 2^64 := subvalid g.list (g.headerRead (d := 8) (by decide))
  have h16 : (a.b.actions + 16).toNat + 8 ≤ 2^64 := subvalid g.list (g.headerRead (d := 16) (by decide))
  rw [Room.ARM64.size,Room.ARM64.count,Room.ARM64.reserve,k.actions,k.reserved,
    read_word _ _ h0,read_word _ _ h16,read_word _ _ h8,read_word _ _ (show a.b.reserve.toNat+8 ≤ 2^64 from g.reserveWord)]
  exact ⟨data.size,data.count,data.reserved,data.offset⟩

theorem AtRoom.apart (k : AtRoom a s i) (e : Loaded l a) (img : RoomImage a) :
    ∀ j d, j < Room.ARM64.imageBytes.length → d < 8 →
      (roomLoad (a.calls (roomSite os.profile i))).actualEntry + BitVec.ofNat 64 j ≠
        s.readReg64 .x2 + BitVec.ofNat 64 d := by
  intro j d hj hd
  rw [roomLoadEntry,roomEntry e,k.out]
  intro equal
  apply (img.protectedData _ (Quic.HeapAlloc.Registered.offset_in img.valid
    (a := a.b.child .room) (w := (roomCode a.b).size) (by simp [HeapAlloc.Registered.inside,roomCode]) hj)).2.2
  rw [equal]
  exact offset_in e.geometry.scratch (e.geometry.frameWord (roomFit _) (by decide)) hd

end Quic.ConnTell.ARM64
