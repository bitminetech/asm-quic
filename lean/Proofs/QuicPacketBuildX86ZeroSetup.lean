import Proofs.QuicPacketBuildX86ZeroSites
import Proofs.QuicPacketBuildSelection

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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
def zeroSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+57,5,[(.read,cell p b 88,8)]⟩,
   ⟨b.entry+62,4,[]⟩,
   ⟨b.entry+66,5,[(.write,cell p b 24,8)]⟩,
   ⟨b.entry+71,3,[]⟩,
   ⟨b.entry+74,5,[]⟩,
   ⟨b.entry+79,5,[(.write,cell p b 96,8)]⟩,
   ⟨b.entry+84,5,[]⟩]

theorem zeroSetupScope (e : Loaded l a) : Scoped os.profile a.b (zeroSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 57)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 88,8)) (g.slotRead (i := 88) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 66)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 24,8)) (g.cellWrite (i := 24) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 71)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 74)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 79)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (g.cellWrite (i := 96) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def zeroSlots (a : Invocation os) :=
  (96,(160 : Address)) :: (24,a.b.sprec) :: dataSlots a

theorem zeroSetup (e : Loaded l a) (h : Active a s 57 (BitVec.ofNat 64 a.b.start))
    (bank : Installed os.profile a.b m (bytes s.mem)
      ((88,a.b.selection.offset)::dataSlots a)) :
    ∃ t, Path engine os.profile a.b (zeroSetupLog os.profile a.b) s t ∧
      Active a t 89 (BitVec.ofNat 64 a.b.start) ∧
      Installed os.profile a.b m (bytes t.mem) (zeroSlots a) ∧
      t.regs.rdi = a.b.packet ∧ t.regs.rsi = cell os.profile a.b 96 := by
  have g := e.geometry
  have fit := bank.cellValid g List.mem_cons_self
  have got := bank.value _ _ List.mem_cons_self
  have loc : s.regs.rsp+88 = cell os.profile a.b 88 := by rw [h.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+88) = a.b.selection.offset := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ fit];exact got
  have cnt : s.regs.rsp+96 = cell os.profile a.b 96 := by rw [h.sp];rfl
  have wr := g.cellWrite (i := 96) (by cases os <;> decide)
  have pos : s.regs.rsp+24 = cell os.profile a.b 24 := by rw [h.sp];rfl
  have wr0 := g.cellWrite (i := 24) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry+57 := h.pc
  let u1 := inst57 s
  have r0 := at_inst57 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+88,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+62 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst62 u1
  have r1 := at_inst62 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have ptr : u2.regs.rax = a.b.sprec := by
    change s.regs.rbx + s.mem.readSize .q (s.regs.rsp+88) = _
    rw [value,h.connection];exact g.selection.2
  have p2 : u2.rip = a.b.entry+66 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst66 u2
  have r2 := at_inst66 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,s.regs.rsp+24,8)]⟩] u2 u3 at r2
  rw [p2,pos] at r2
  obtain ⟨fr,mem⟩ := store_at e (s := u2) h.frame (t := u3) (w := a.b.sprec) wr0
    (by rw [← pos,← ptr];rfl)
  have savedPtr := bank.drop.push (i := 24) (w := a.b.sprec) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p3 : u3.rip = a.b.entry+71 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst71 u3
  have r3 := at_inst71 (s := u3) e fr h.live p3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+74 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst74 u4
  have r4 := at_inst74 (s := u4) e fr h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+79 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst79 u5
  have r5 := at_inst79 (s := u5) e fr h.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,5,[(.write,s.regs.rsp+96,8)]⟩] u5 u6 at r5
  rw [p5,cnt] at r5
  obtain ⟨frame,bytesEq⟩ := store_at e (s := u5) fr (t := u6) (w := 160) wr
    (by rw [← cnt];rfl)
  have pushed := savedPtr.push (i := 96) (w := 160) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) bytesEq
  have p6 : u6.rip = a.b.entry+84 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst84 u6
  have r6 := at_inst84 (s := u6) e frame h.live p6
  change Path engine os.profile a.b [⟨u6.rip,5,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+89 := by
    change u6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨frame,p7,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,
    pushed,h.packet,cnt⟩

end Quic.PacketBuild.X86_64
