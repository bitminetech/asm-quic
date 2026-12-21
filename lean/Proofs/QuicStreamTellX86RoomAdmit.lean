import Proofs.QuicStreamTellX86RoomReady
import Expected.QuicStreamTellX86RoomImage
import Proofs.QuicStreamTellCalls
import Proofs.QuicStreamTellX86Frame

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Room.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {i : Fin 5} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

theorem xstack (os : OS) : os.profile.stack = 8 := by cases os <;> rfl

theorem nestedSlot {b : Buffers} (g : Geometry os.profile b) :
    inside (b.scratch os.profile) (childSP os.profile b) 8 := by
  have base := g.stack_nat
  have fp := g.fp_nat
  have bound := g.below
  have below : 8 ≤ depth os.profile := by cases os <;> decide
  unfold childSP inside
  rw [g.nested_sp,xstack]
  simp only [Buffers.scratch,writable] at *
  omega

theorem returnSeparate {b : Buffers} (g : Geometry os.profile b) {d : Nat}
    (fit : d+8 ≤ frame os.profile) {j i : Nat} (hj : j < 8) (hi : i < 8) :
    childSP os.profile b + BitVec.ofNat 64 i ≠ cell os.profile b d + BitVec.ofNat 64 j := by
  have x : (childSP os.profile b + BitVec.ofNat 64 i).toNat =
      (childSP os.profile b).toNat+i :=
    Quic.HeapAlloc.Registered.offset_nat (subvalid g.scratch (nestedSlot g)) (w := 1) hi (by decide)
  have y : (cell os.profile b d + BitVec.ofNat 64 j).toNat =
      (cell os.profile b d).toNat+j :=
    Quic.HeapAlloc.Registered.offset_nat (subvalid g.stack (g.frameRead fit (by decide))) (w := 1) hj (by decide)
  have h : 8 ≤ (b.fp os.profile).toNat := by
    have bound := g.below
    have below : 8 ≤ depth os.profile := by cases os <;> decide
    unfold writable at bound
    rw [g.fp_nat]
    omega
  intro eq
  rw [eq,y,g.cellNat fit,childSP,g.nested_sp,xstack] at x
  omega

variable {q : Request} {state : Quic.StreamTell.State}

theorem AtRoom.establishEntry (k : AtRoom a s i) (e : Loaded l a) (z : RoomImage a)
    (data : RoomData os.profile a.b (bytes s.mem) q state) :
    (Room.X86_64.registered (roomOS os)).admitted (roomLoad (a.calls (roomSite os.profile i))) s := by
  have g := e.geometry
  have link := e.located.protected e.link e.incoming.1 g (roomSite os.profile i) (roomFit _)
  rw [callBytes] at link
  obtain ⟨size,count,reserve,offset⟩ := k.words g data
  have packed := data.packed
  have slot := subinside (Geometry.scratchStack _ _) (nestedSlot g)
  have resume := e.located.resume e.link e.incoming.1 g (roomSite os.profile i)
  have canon : canonical (continuation (a.calls (roomSite os.profile i))) = true := by
    apply (e.executable _ _).2
    unfold Executable Region.Contains
    unfold inside at resume
    omega
  refine ⟨a.readable,a.writable,a.executable,k.live,?_,?_,?_,?_,offset,?_,?_,?_,?_,?_,?_,k.df,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,k.apart e z,?_⟩
  · rw [roomLoadEntry,roomEntry e]
    exact k.image z
  · rw [roomLoadEntry,roomEntry e]
    exact k.pc
  · rw [size]
    exact g.header
  · rw [count,size]
    omega
  · exact k.link.trans (roomTarget _)
  · rw [k.link];exact canon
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
  · rw [k.sp];exact subvalid g.stack slot
  · rw [roomLoadEntry,roomEntry e]
    exact z.valid
  · rw [k.actions]
    exact fun _ hj => (e.readable _ (.inr (.inr (.inl (offset_in g.list g.headerInside hj))))).1
  · rw [k.reserved]
    exact fun _ hj => (e.readable _ (.inr (.inr (.inr
      (offset_in g.stack (g.frameRead (reserveFit _) (by decide)) hj))))).1
  · rw [k.out]
    exact fun _ hj => (e.writable _ (g.writeByte (g.cellWrite (roomFit _)) hj)).1
  · rw [k.sp]
    exact fun _ hj => (e.readable _ (.inr (.inr (.inr (offset_in g.stack slot hj))))).1
  · rw [roomLoadEntry,roomEntry e]
    exact fun _ hj => (z.executable _ (offset_in z.valid (a := a.b.child .room)
      (w := (roomCode a.b).size) (by simp [HeapAlloc.Registered.inside,roomCode]) hj)).1
  · rw [k.out,k.actions]
    exact g.cellList (roomFit _)
  · rw [k.out,k.reserved]
    exact g.cellApart (roomFit _) (reserveFit _) (roomApart _)
  · rw [k.sp,k.out]
    exact fun _ _ hi hj => returnSeparate g (roomFit _) hj hi
  · rw [k.out,roomLoadCall]
    exact link

end Quic.StreamTell.X86_64
