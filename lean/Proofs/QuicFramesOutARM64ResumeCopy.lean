import Proofs.QuicFramesOutARM64ChooseCopy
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


structure PayloadDone (a : Invocation os) (s : Arm64.State) (q : Quic.FramesOut.State) : Prop where
  active : Active a s 904 (sizeCursor a.b q)
  dst : reg s 0 = (a.b.atByte (payloadEnd a.b q))
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (cryptoSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (payloadState a q)

def resumeCopyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+848,4,[(.read,cell p b 216,8)]⟩,
   ⟨b.entry+852,4,[]⟩]

theorem resumeCopyScope (e : Loaded l a) : Scoped os.profile a.b (resumeCopyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 848)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 216,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 216) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 852)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resumeCopy (e : Loaded l a) (before : AfterCopy a s q) :
    ∃ t, Path engine os.profile a.b (resumeCopyLog os.profile a.b) s t ∧ PayloadDone a t q := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have hit : (216,a.b.atByte (payloadEnd a.b q)) ∈ copySlots a q := .head _
  have loc : s.sp+216 = cell os.profile a.b 216 := by rw [h.sp];rfl
  have word : s.mem.read64 (s.sp+216) = a.b.atByte (payloadEnd a.b q) := by
    rw [loc,read_word _ _ (bank.cellValid g hit)]
    exact bank.value _ _ hit
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have p0 : s.pc = a.b.entry+848 := h.pc
  let u1 := inst848 s
  have r0 := at_inst848 (s := s) e h.frame h.live p0 al (h.frame.read e _ _ (by rw [loc];exact bank.cellRead g hit))
  change Path engine os.profile a.b [⟨a.b.entry+848,4,[(.read,s.sp+216,8)]⟩] s u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+852 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have jump := at_inst852 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+852,4,[]⟩] u1 (inst852 u1) at jump
  have target : u1.pc+52 = a.b.entry+904 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst852,target] at jump
  exact ⟨_,(r0).append jump,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,word,m,bank.drop.drop,view⟩

end Quic.FramesOut.ARM64
