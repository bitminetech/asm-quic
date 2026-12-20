import Proofs.QuicAppFramesX86IndexSites
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

variable {q : Quic.AppFrames.State} {c : Control}


variable {x : Slot} {m : Bytes} {n : Nat}

def indexSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+882,5,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+887,7,[]⟩,
   ⟨b.entry+894,5,[]⟩,
   ⟨b.entry+899,5,[]⟩]

theorem setupLookup (e : Loaded l a) (x : Slot) (h : Active a s 882 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (value : s.regs.rdi = BitVec.ofNat 64 x.index.toNat) :
    ∃ t, Path engine os.profile a.b (indexSetupLog os.profile a.b) s t ∧
      BeforeLookup a m n x t ∧ Scoped os.profile a.b (indexSetupLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 80) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry+882 := h.pc
  have f0 := h.frame
  let u1 := inst882 s
  have loc : s.regs.rsp+80 = cell os.profile a.b 80 := by
    change s.regs.rsp+80 = _
    rw [h.sp];rfl
  have r0 := at_inst882 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+80,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := BitVec.ofNat 64 x.index.toNat) wr
    (by rw [← loc,← value];rfl)
  have pushed := bank.push (i := 80) (w := BitVec.ofNat 64 x.index.toNat) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p1 : u1.rip = a.b.entry+887 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst887 u1
  have r1 := at_inst887 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,7,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry+894 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst894 u2
  have r2 := at_inst894 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry+899 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst899 u3
  have r3 := at_inst899 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry+904 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have active : Active a u4 904 n :=
    ⟨f4,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩
  have table : u4.regs.rdi = tablePtr a.b := by
    change s.regs.r15+928 = _
    rw [h.arena];rfl
  have inp : u4.regs.rsi = indexInput os.profile a.b := by
    change s.regs.rsp+80 = _
    rw [h.sp];cases os <;> rfl
  have out : u4.regs.rdx = indexOutput os.profile a.b := by
    change s.regs.rsp+88 = _
    rw [h.sp];cases os <;> rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),⟨active,?_,table,inp,out⟩,?_⟩
  · unfold lookupSlots
    rw [show indexOffset os.profile = 80 by cases os <;> rfl]
    exact pushed
  refine Scoped.cons (g.observed (d := 882)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 80,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 887)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 894)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 899)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.AppFrames.X86_64
