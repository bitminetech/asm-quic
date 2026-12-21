import Proofs.QuicFramesOutX86CommitCursor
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


open Quic.StreamFree.Registered (written)
variable {t : Cpu}

def sentWriteLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+960,5,[(.read,cell p b 112,8)]⟩,
   ⟨b.entry+965,5,[(.read,cell p b 120,8)]⟩,
   ⟨b.entry+970,4,[]⟩,
   ⟨b.entry+974,7,[(.write,b.sprec+384,8)]⟩]

theorem sentWriteScope (e : Loaded l a) : Scoped os.profile a.b (sentWriteLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 960)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 112,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 112) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 965)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 120,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 120) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 970)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 974)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.sprec+384,8)) (Field.crypto.write a.b os.profile))) ?_
  exact .empty

theorem sentWrite (e : Loaded l a) (h : Active a s 960 (payloadEnd a.b q))
    (bank : Installed os.profile a.b m (bytes s.mem) (cryptoSlots a q)) :
    ∃ t, Path engine os.profile a.b (sentWriteLog os.profile a.b) s t ∧
      Active a t 981 (payloadEnd a.b q) ∧
      t.regs.rcx = q.sent.toBitVec ∧ t.regs.rdx = (sendWord a.b q) ∧
      Installed os.profile a.b (written m (a.b.sprec+384) (q.sent.toBitVec + sendWord a.b q)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have wr : writes os.profile a.b (a.b.sprec+384) 8 := Field.crypto.write _ _
  have hit0 : (112,q.sent.toBitVec) ∈ cryptoSlots a q := .tail _ (.head _)
  have hit1 : (120,sendWord a.b q) ∈ cryptoSlots a q := .head _
  have loc0 : s.regs.rsp+112 = cell os.profile a.b 112 := by rw [h.sp];rfl
  have load0 : s.mem.readSize .q (s.regs.rsp+112) = q.sent.toBitVec := by
    rw [loc0,read_word _ _ (bank.cellValid g hit0)]
    exact bank.value _ _ hit0
  have loc1 : s.regs.rsp+120 = cell os.profile a.b 120 := by rw [h.sp];rfl
  have load1 : s.mem.readSize .q (s.regs.rsp+120) = sendWord a.b q := by
    rw [loc1,read_word _ _ (bank.cellValid g hit1)]
    exact bank.value _ _ hit1
  have p0 : s.rip = a.b.entry+960 := h.pc
  let u1 := inst960 s
  have r0 := at_inst960 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+112,8)]⟩] s u1 at r0
  rw [p0,loc0] at r0
  have p1 : u1.rip = a.b.entry+965 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst965 u1
  have r1 := at_inst965 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.read,s.regs.rsp+120,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  have p2 : u2.rip = a.b.entry+970 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst970 u2
  have r2 := at_inst970 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+974 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst974 u3
  have r3 := at_inst974 (s := u3) e h.frame h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,7,[(.write,s.regs.r14+384,8)]⟩] u3 u4 at r3
  rw [p3,h.sprec] at r3
  have p4 : u4.rip = a.b.entry+981 := by
    change u3.rip+7 = _
    rw [p3,BitVec.add_assoc];rfl
  have store : u4.mem = s.mem.writeSize .q (a.b.sprec+384) (q.sent.toBitVec + sendWord a.b q) := by
    rw [← h.sprec,← load0,← load1]
    rfl
  obtain ⟨frame,wrote⟩ := store_at (t := u4) e h.frame wr store
  exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨frame,p4,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,load0,load1,
    bank.drop.drop.writeState g (Field.crypto.valid g) wrote⟩

end Quic.FramesOut.X86_64
