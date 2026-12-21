import Proofs.QuicFramesOutX86InlineWalk
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}

def inlineStartLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+949,3,[]⟩]

theorem inlineStartScope (e : Loaded l a) : Scoped os.profile a.b (inlineStartLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 949)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem startInline (e : Loaded l a) (before : Pointers a s 949 q)
    (go : emitCrypto a.b q = true) :
    ∃ t, Path engine os.profile a.b (inlineStartLog os.profile a.b) s t ∧
      Inline a q (bytes s.mem) t 952 0 (sendCount a.b q) := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have room := payloadRoomOf go
  have filled := Progress.start room (room.view g e.ownership bank view)
  have p0 : s.rip = a.b.entry+949 := h.pc
  let u1 := inst949 s
  have r0 := at_inst949 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+952 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨_,r0,⟨h.frame,p1,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,filled,Nat.zero_add _,?_,?_,before.count⟩
  · rw [show ∀ x : Address, address x 0 = x from fun x => BitVec.add_zero x];exact before.dst
  · rw [show ∀ x : Address, address x 0 = x from fun x => BitVec.add_zero x];exact before.src

end Quic.FramesOut.X86_64
