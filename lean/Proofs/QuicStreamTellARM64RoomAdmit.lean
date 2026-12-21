import Proofs.QuicStreamTellARM64RoomReady
import Expected.QuicStreamTellARM64RoomImage
import Proofs.QuicStreamTellCalls
import Proofs.QuicStreamTellARM64Frame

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

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

variable {q : Request} {state : Quic.StreamTell.State}

theorem AtRoom.establishEntry (k : AtRoom a s i) (e : Loaded l a) (z : RoomImage a)
    (data : RoomData os.profile a.b (bytes s.mem) q state) :
    (Room.ARM64.registered (roomOS os)).admitted (roomLoad (a.calls (roomSite os.profile i))) s := by
  have g := e.geometry
  have link := e.located.protected e.link e.incoming.1 g (roomSite os.profile i) (roomFit _)
  rw [callBytes] at link
  obtain ⟨size,count,reserve,offset⟩ := k.words g data
  have packed := data.packed
  refine ⟨?_,k.live,?_,?_,?_,offset,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,k.apart e z,?_⟩
  · rw [roomLoadEntry,roomEntry e]
    exact k.image z
  · rw [roomLoadEntry,roomEntry e]
    exact k.pc
  · rw [size]
    exact g.header
  · rw [count,size]
    omega
  · exact k.link.trans (roomTarget _)
  · rw [k.actions]
    exact g.aligned _ (by simp)
  · rw [k.reserved]
    exact g.cellAligned (reserveFit _) (by cases os <;> decide)
  · rw [k.out]
    exact g.cellAligned (roomFit _) (by cases os <;> decide)
  · rw [k.sp]
    exact g.nested_aligned.trans (by cases os <;> rfl)
  · rw [k.actions]
    exact subvalid g.list g.headerInside
  · rw [k.reserved]
    exact g.frameFit (reserveFit _)
  · rw [k.out]
    exact g.frameFit (roomFit _)
  · rw [roomLoadEntry,roomEntry e]
    exact z.valid
  · rw [k.actions]
    exact k.frame.read e _ _ (.inr (.inr (.inl (by simpa using g.headerRead (d := 0) (by decide)))))
  · rw [k.actions]
    exact k.frame.read e _ _ (.inr (.inr (.inl (g.headerRead (d := 16) (by decide)))))
  · rw [k.reserved]
    exact k.frame.read e _ _ (.inr (.inr (.inr (g.frameRead (reserveFit _) (by decide)))))
  · rw [k.out]
    exact k.frame.write e _ _ (g.cellWrite (roomFit _))
  · rw [k.out,k.actions]
    exact g.cellList (roomFit _)
  · rw [k.out,k.reserved]
    exact g.cellApart (roomFit _) (reserveFit _) (roomApart _)
  · rw [k.out,roomLoadCall]
    exact link

end Quic.StreamTell.ARM64
