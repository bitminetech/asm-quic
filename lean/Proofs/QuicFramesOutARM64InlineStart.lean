import Proofs.QuicFramesOutARM64Chunks
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}

def inlineStartLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+856,4,[(.read,cell p b 208,8)]⟩]

theorem inlineStartScope (e : Loaded l a) : Scoped os.profile a.b (inlineStartLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 856)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 208,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 208) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty

theorem startInline (e : Loaded l a) (before : Pointers a s 856 q)
    (go : emitCrypto a.b q = true) :
    ∃ t, Path engine os.profile a.b (inlineStartLog os.profile a.b) s t ∧
      Inline a q (bytes s.mem) t 860 0 (sendCount a.b q) := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have room := payloadRoomOf go
  have filled := Progress.start room (room.view g e.ownership bank view)
  have hit : (208,sendWord a.b q) ∈ copySlots a q := .tail _ (.head _)
  have loc : s.sp+208 = cell os.profile a.b 208 := by rw [h.sp];rfl
  have word : s.mem.read64 (s.sp+208) = sendWord a.b q := by
    rw [loc,read_word _ _ (bank.cellValid g hit)]
    exact bank.value _ _ hit
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have p0 : s.pc = a.b.entry+856 := h.pc
  let u1 := inst856 s
  have r0 := at_inst856 (s := s) e h.frame h.live p0 al (h.frame.read e _ _ (by rw [loc];exact bank.cellRead g hit))
  change Path engine os.profile a.b [⟨a.b.entry+856,4,[(.read,s.sp+208,8)]⟩] s u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+860 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨_,r0,⟨h.frame,p1,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,filled,Nat.zero_add _,?_,?_,word⟩
  · rw [show ∀ x : Address, address x 0 = x from fun x => BitVec.add_zero x];exact before.dst
  · rw [show ∀ x : Address, address x 0 = x from fun x => BitVec.add_zero x];exact before.src

end Quic.FramesOut.ARM64
