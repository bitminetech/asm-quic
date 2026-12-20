import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86Positive

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def moveLossLog (b : Buffers) : List Event :=
  [⟨b.entry+951,7,[(.read,b.stream+136,8)]⟩,
   ⟨b.entry+958,7,[(.write,b.stream+136,8)]⟩]

theorem moveLossScope (e : Loaded l a) : Scoped os.profile a.b (moveLossLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 951)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+136,8)) (show reads os.profile a.b (a.b.stream+136) 8 from
        .inl (g.streamRead (i := 136) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 958)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+136,8)) (headWrite os.profile a.b))) ?_
  exact .empty

theorem moveLoss (e : Loaded l a) (src : DataAt a s 951 q)
    (actual : s.regs.rax.toNat = n) (fit : (q.losses.slot 0).first+n < 2^64) :
    ∃ t, Path engine os.profile a.b (moveLossLog a.b) s t ∧
      DataAt a t 965 (moveHead q n) ∧
      t.regs.rax.toNat = (q.losses.slot 0).first+n := by
  have g := e.geometry
  have wr := headWrite os.profile a.b
  obtain ⟨first,last⟩ := LossImage.head (q := q) (src.words e).losses
  obtain ⟨h,m,bank,data⟩ := src
  have sum := wordAdd first actual fit
  let u := inst951 s
  let t := inst958 u
  have p0 : s.rip = a.b.entry+951 := h.pc
  have p1 : u.rip = a.b.entry+958 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have pc : t.rip = a.b.entry+965 := by
    change u.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have r0 := at_inst951 e h.frame h.live p0
  have r1 := at_inst958 (s := u) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0 r1
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbp+136,8)]⟩] s u at r0
  change Path engine os.profile a.b [⟨u.rip,7,[(.write,s.regs.rbp+136,8)]⟩] u t at r1
  rw [p0,h.stream] at r0
  rw [p1,h.stream] at r1
  have total : u.regs.rax.toNat = (q.losses.slot 0).first+n := by
    change (s.regs.rax + s.mem.readSize .q (s.regs.rbp+136)).toNat = _
    rw [h.stream,BitVec.add_comm];exact sum
  have store : t.mem = s.mem.writeSize .q (a.b.stream+136) u.regs.rax := by
    change s.mem.writeSize .q (s.regs.rbp+136) u.regs.rax = _
    rw [h.stream]
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨t,r0.append r1,⟨⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    _,bank.writeState g (g.streamRead (i := 136) (by decide)) mem,data.move g total⟩,total⟩

end Quic.StreamOut.X86_64
