import Proofs.QuicFramesOutX86AckCallSites
import Proofs.QuicFramesOutX86CloseEnd
import Proofs.QuicFramesOutX86Invoke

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

variable {n : Nat}

def ackSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+183,7,[]⟩,
   ⟨b.entry+190,3,[]⟩,
   ⟨b.entry+193,3,[]⟩,
   ⟨b.entry+196,5,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+201,7,[(.read,b.arena+208,8)]⟩,
   ⟨b.entry+208,5,[(.write,cell p b 40,8)]⟩,
   ⟨b.entry+213,5,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+218,3,[]⟩,
   ⟨b.entry+221,5,[]⟩,
   ⟨b.entry+226,5,[]⟩]

theorem ackSetupScope (e : Loaded l a) : Scoped os.profile a.b (ackSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 183)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 190)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 193)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (g.cellWrite (i := 32) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 201)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena+208,8)) (show reads os.profile a.b (a.b.arena+208) 8 from .inl g.clockRead))) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (g.cellWrite (i := 40) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 213)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) (g.cellWrite (i := 48) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 218)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 221)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 226)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackSetup (e : Loaded l a) (start : Opened a s 183) :
    ∃ t, Path engine os.profile a.b (ackSetupLog os.profile a.b) s t ∧
      Active a t 231 0 ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (ackSlots os.profile a.b (dataSlots a)) ∧
      t.regs.rdi = a.b.sprec ∧
      t.regs.rsi = (scratchAt os.profile a.b 0) ∧
      t.regs.rdx = a.b.output ∧
      t.regs.rcx = (scratchAt os.profile a.b 24) := by
  have g := e.geometry
  have h := start.1
  have bank := start.2
  have p0 : s.rip = a.b.entry+183 := h.pc
  have wr0 := g.cellWrite (i := 32) (by cases os <;> decide)
  have wr1 := g.cellWrite (i := 40) (by cases os <;> decide)
  have wr2 := g.cellWrite (i := 48) (by cases os <;> decide)
  have base : s.regs.r13 - 1184 = a.b.output := by rw [h.limit,ackOutput]
  let u1 := inst183 s
  have r0 := at_inst183 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,7,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+190 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst190 u1
  have r1 := at_inst190 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+193 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst193 u2
  have r2 := at_inst193 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+196 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst196 u3
  have loc0 : u3.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  have value0 : u3.regs.rax = BitVec.ofNat 64 a.b.start := by
    change s.regs.r12 - (s.regs.r13 - 1184) = _
    rw [h.cursor,base,ackStart]
  have r3 := at_inst196 (s := u3) e h.frame h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.write,u3.regs.rsp+32,8)]⟩] u3 u4 at r3
  rw [p3,loc0] at r3
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u4) (w := BitVec.ofNat 64 a.b.start) wr0
    (by rw [← loc0,← value0] <;> rfl)
  have bank0 := bank.push (i := 32) (w := BitVec.ofNat 64 a.b.start) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  have p4 : u4.rip = a.b.entry+201 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst201 u4
  have r4 := at_inst201 (s := u4) e fr0 h.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,7,[(.read,s.regs.r15+208,8)]⟩] u4 u5 at r4
  rw [p4,h.arena] at r4
  have p5 : u5.rip = a.b.entry+208 := by
    change u4.rip+7 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst208 u5
  have loc1 : u5.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  have value1 : u5.regs.rax = BitVec.ofNat 64 a.b.now := by
    change u4.mem.readSize .q (s.regs.r15+208) = _
    rw [h.arena,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.state g.clockRead)]
    exact bank0.ackClock g (fun v fit => Quic.TPWrite.X86_64.read_word _ _ fit) e.fields
  have r5 := at_inst208 (s := u5) e fr0 h.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,5,[(.write,u5.regs.rsp+40,8)]⟩] u5 u6 at r5
  rw [p5,loc1] at r5
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u6) (w := BitVec.ofNat 64 a.b.now) wr1
    (by rw [← loc1,← value1] <;> rfl)
  have bank1 := bank0.push (i := 40) (w := BitVec.ofNat 64 a.b.now) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p6 : u6.rip = a.b.entry+213 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst213 u6
  have loc2 : u6.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp];rfl
  have value2 : u6.regs.rbp = BitVec.ofNat 64 a.b.space := h.space
  have r6 := at_inst213 (s := u6) e fr1 h.live p6
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r6
  change Path engine os.profile a.b [⟨u6.rip,5,[(.write,u6.regs.rsp+48,8)]⟩] u6 u7 at r6
  rw [p6,loc2] at r6
  obtain ⟨fr2,mem2⟩ := store_at e fr1 (t := u7) (w := BitVec.ofNat 64 a.b.space) wr2
    (by rw [← loc2,← value2] <;> rfl)
  have bank2 := bank1.push (i := 48) (w := BitVec.ofNat 64 a.b.space) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem2
  have p7 : u7.rip = a.b.entry+218 := by
    change u6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst218 u7
  have r7 := at_inst218 (s := u7) e fr2 h.live p7
  change Path engine os.profile a.b [⟨u7.rip,3,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have p8 : u8.rip = a.b.entry+221 := by
    change u7.rip+3 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst221 u8
  have r8 := at_inst221 (s := u8) e fr2 h.live p8
  change Path engine os.profile a.b [⟨u8.rip,5,[]⟩] u8 u9 at r8
  rw [p8] at r8
  have p9 : u9.rip = a.b.entry+226 := by
    change u8.rip+5 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst226 u9
  have r9 := at_inst226 (s := u9) e fr2 h.live p9
  change Path engine os.profile a.b [⟨u9.rip,5,[]⟩] u9 u10 at r9
  rw [p9] at r9
  have p10 : u10.rip = a.b.entry+231 := by
    change u9.rip+5 = _
    rw [p9,BitVec.add_assoc];rfl
  refine ⟨u10,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9))))))))),
    ⟨fr2,p10,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,?_,h.sprec,?_,base,?_⟩
  · cases os <;> exact bank2
  · change s.regs.rsp+32 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp+56 = _
    rw [h.sp];cases os <;> rfl

end Quic.FramesOut.X86_64
