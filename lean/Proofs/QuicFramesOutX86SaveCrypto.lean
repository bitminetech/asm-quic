import Proofs.QuicFramesOutX86Staging
import Proofs.QuicFramesOutX86Transfer
import Proofs.QuicFramesOutX86CryptoTag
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


def cryptoSlots (a : Invocation os) (q : Quic.FramesOut.State) :=
  (120,sendWord a.b q)::(112,q.sent.toBitVec)::dataSlots a

theorem cryptoPutRoom (a : Invocation os) (q : Quic.FramesOut.State) : putRoom os.profile (cryptoSlots a q) := by
  cases os <;> simp [putRoom,cryptoSlots,dataSlots,saved,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]

def saveCryptoLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+733,5,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry+738,5,[(.write,cell p b 120,8)]⟩,
   ⟨b.entry+743,3,[]⟩,
   ⟨b.entry+746,3,[]⟩]

theorem saveCryptoScope (e : Loaded l a) : Scoped os.profile a.b (saveCryptoLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 733)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 112,8)) (g.cellWrite (i := 112) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 738)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 120,8)) (g.cellWrite (i := 120) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 743)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 746)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveCrypto (e : Loaded l a) (h : Active a s 733 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) (picked : Chosen a.b s q) :
    ∃ t, Path engine os.profile a.b (saveCryptoLog os.profile a.b) s t ∧
      Active a t 749 n ∧ Installed os.profile a.b m (bytes t.mem) (cryptoSlots a q) ∧
      t.regs.rdi = a.b.atByte n ∧ t.regs.rsi = q.sent.toBitVec := by
  have g := e.geometry
  have wr0 := g.cellWrite (i := 112) (by cases os <;> decide)
  have loc0 : s.regs.rsp+112 = cell os.profile a.b 112 := by
    rw [h.sp];rfl
  have wr1 := g.cellWrite (i := 120) (by cases os <;> decide)
  have loc1 : s.regs.rsp+120 = cell os.profile a.b 120 := by
    rw [h.sp];rfl
  have p0 : s.rip = a.b.entry+733 := h.pc
  let u1 := inst733 s
  have r0 := at_inst733 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+112,8)]⟩] s u1 at r0
  rw [p0,loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := q.sent.toBitVec) wr0
    (by rw [← loc0,← picked.1] <;> rfl)
  have bank0 := bank.push (i := 112) (w := q.sent.toBitVec) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  have p1 : u1.rip = a.b.entry+738 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst738 u1
  have r1 := at_inst738 (s := u1) e fr0 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+120,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u2) (w := sendWord a.b q) wr1
    (by rw [← loc1,← picked.2] <;> rfl)
  have bank1 := bank0.push (i := 120) (w := sendWord a.b q) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p2 : u2.rip = a.b.entry+743 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst743 u2
  have r2 := at_inst743 (s := u2) e fr1 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+746 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst746 u3
  have r3 := at_inst746 (s := u3) e fr1 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+749 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),⟨fr1,p4,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank1,h.cursor,picked.1⟩

end Quic.FramesOut.X86_64
