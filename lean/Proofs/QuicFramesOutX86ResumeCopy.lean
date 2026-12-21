import Proofs.QuicFramesOutX86ChooseCopy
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


structure PayloadDone (a : Invocation os) (s : Cpu) (q : Quic.FramesOut.State) : Prop where
  active : Active a s 957 (sizeCursor a.b q)
  dst : s.regs.rax = (a.b.atByte (payloadEnd a.b q))
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (cryptoSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (payloadState a q)

def resumeCopyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+931,8,[(.read,cell p b 144,8)]⟩,
   ⟨b.entry+939,8,[(.read,cell p b 152,8)]⟩,
   ⟨b.entry+947,2,[]⟩]

theorem resumeCopyScope (e : Loaded l a) : Scoped os.profile a.b (resumeCopyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 931)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 144,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 144) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 939)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 152,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 152) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 947)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resumeCopy (e : Loaded l a) (before : AfterCopy a s q) :
    ∃ t, Path engine os.profile a.b (resumeCopyLog os.profile a.b) s t ∧ PayloadDone a t q := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have hit : (152,a.b.atByte (payloadEnd a.b q)) ∈ copySlots a q := .head _
  have loc : s.regs.rsp+152 = cell os.profile a.b 152 := by rw [h.sp];rfl
  have word : s.mem.readSize .q (s.regs.rsp+152) = a.b.atByte (payloadEnd a.b q) := by
    rw [loc,read_word _ _ (bank.cellValid g hit)]
    exact bank.value _ _ hit
  have first : s.regs.rsp+144 = cell os.profile a.b 144 := by rw [h.sp];rfl
  have p0 : s.rip = a.b.entry+931 := h.pc
  let u1 := inst931 s
  have r0 := at_inst931 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rsp+144,8)]⟩] s u1 at r0
  rw [p0,first] at r0
  have p1 : u1.rip = a.b.entry+939 := by
    change s.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst939 u1
  have r1 := at_inst939 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,8,[(.read,s.regs.rsp+152,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  have p2 : u2.rip = a.b.entry+947 := by
    change u1.rip+8 = _
    rw [p1,BitVec.add_assoc];rfl
  have jump := at_inst947 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 (inst947 u2) at jump
  have target : u2.rip+2+8 = a.b.entry+957 := by
    rw [p2];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+957) = true := (e.executable _ (g.site (d := 957) (by rw [size os];decide))).2
  rw [p2] at jump
  erw [inst947,target,Cpu.setRipChecked,if_pos canon] at jump
  exact ⟨_,(r0.append (r1)).append jump,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,word,m,bank.drop.drop,view⟩

end Quic.FramesOut.X86_64
