import Proofs.QuicStreamOutX86DeleteSites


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

variable {m : Bytes} {n : Nat}

def deleteSlots (a : Invocation os) := (40,(4 : Address))::(32,0)::dataSlots a

structure BeforeDelete (a : Invocation os) (m : Bytes) (n : Nat) (s : Cpu) : Prop where
  active : Active a s (callOffset .remove) n
  bank : Installed os.profile a.b m (bytes s.mem) (deleteSlots a)
  list : s.regs.rdi = listBase a.b
  arg : s.regs.rsi = cell os.profile a.b 32

def deleteSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+974,7,[]⟩,
   ⟨b.entry+981,9,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+990,9,[(.write,cell p b 40,8)]⟩,
   ⟨b.entry+999,5,[]⟩]

theorem setupDelete (e : Loaded l a) (h : Active a s 974 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (deleteSetupLog os.profile a.b) s t ∧
      BeforeDelete a m n t ∧ Scoped os.profile a.b (deleteSetupLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 974 := h.pc
  have f0 := h.frame
  let u1 := inst974 s
  have r0 := at_inst974 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨s.rip,7,[]⟩] s u1 at r0
  rw [p0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 981 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst981 u1
  have loc1 : u1.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  have r1 := at_inst981 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,9,[(.write,u1.regs.rsp+32,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  obtain ⟨f2,mem1⟩ := store_at e f1 (t := u2) (w := 0) wr (by rw [← loc1];rfl)
  have first := bank.push (i := 32) (w := 0) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,controlSlots,saved]) mem1
  have p2 : u2.rip = a.b.entry + 990 := by
    change u1.rip + 9 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst990 u2
  have loc2 : u2.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  have r2 := at_inst990 (s := u2) e f2 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,9,[(.write,u2.regs.rsp+40,8)]⟩] u2 u3 at r2
  rw [p2,loc2] at r2
  obtain ⟨f3,mem2⟩ := store_at e f2 (t := u3) (w := 4) hi (by rw [← loc2];rfl)
  have pushed := first.push (i := 40) (w := 4) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,controlSlots,saved]) mem2
  have p3 : u3.rip = a.b.entry + 999 := by
    change u2.rip + 9 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst999 u3
  have r3 := at_inst999 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 1004 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),⟨⟨f4,p4,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,?_,loc1⟩,?_⟩
  · change s.regs.rbp+128 = _
    rw [h.stream];rfl
  refine Scoped.cons (g.observed (d := 974)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 981)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 990)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 999)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.StreamOut.X86_64
