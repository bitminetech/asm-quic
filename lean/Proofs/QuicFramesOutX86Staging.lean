import Proofs.QuicFramesOutX86PutSites
import Proofs.QuicFramesOutPutStage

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

variable {j : VarField} {m : Bytes} {n : Nat} {xs : List (Nat × Address)}

def stageErrorLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+364,5,[(.write,cell pr b 64,8)]⟩,
   ⟨b.entry+369,9,[(.write,cell pr b 72,8)]⟩,
   ⟨b.entry+378,5,[(.write,cell pr b 96,8)]⟩,
   ⟨b.entry+383,5,[]⟩,
   ⟨b.entry+388,5,[]⟩,
   ⟨b.entry+393,5,[]⟩]

theorem stageErrorScope (e : Loaded l a) : Scoped os.profile a.b (stageErrorLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 64,8)) (g.cellWrite (i := 64) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 369)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 72,8)) (g.cellWrite (i := 72) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 378)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (g.cellWrite (i := 96) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 383)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 393)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageError (e : Loaded l a) (h : Active a s 364 n)
    (bank : Installed os.profile a.b m (bytes s.mem) xs) (room : putRoom os.profile xs)
    {dst : Address} (dest : s.regs.rdi = dst)
    (num : s.regs.rsi = (VarField.error.number a.b).toBitVec) :
    ∃ t, Path engine os.profile a.b (stageErrorLog os.profile a.b) s t ∧
      BeforePut a m n (putSaved os.profile dst xs) .error t := by
  have g := e.geometry
  have p0 : s.rip = a.b.entry + 364 := h.pc
  let u1 := inst364 s
  have wr0 := g.cellWrite (i := 64) (by cases os <;> decide)
  have loc0 : s.regs.rsp+64 = cell os.profile a.b 64 := by
    change s.regs.rsp+64 = _
    rw [h.sp];rfl
  have r0 := at_inst364 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
  rw [p0,loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := (VarField.error.number a.b).toBitVec) wr0
    (by rw [← loc0,← num];rfl)
  have p1 : u1.rip = a.b.entry + 369 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst369 u1
  have wr8 := g.cellWrite (i := 72) (by cases os <;> decide)
  have loc8 : u1.regs.rsp+72 = cell os.profile a.b 72 := by
    change s.regs.rsp+72 = _
    rw [h.sp];rfl
  have r1 := at_inst369 (s := u1) e fr0 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,9,[(.write,u1.regs.rsp+72,8)]⟩] u1 u2 at r1
  rw [p1,loc8] at r1
  obtain ⟨fr8,mem8⟩ := store_at e fr0 (t := u2) (w := 8) wr8
    (by rw [← loc8];rfl)
  have p2 : u2.rip = a.b.entry + 378 := by
    change u1.rip + 9 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst378 u2
  have wr32 := g.cellWrite (i := 96) (by cases os <;> decide)
  have loc32 : u2.regs.rsp+96 = cell os.profile a.b 96 := by
    change s.regs.rsp+96 = _
    rw [h.sp];rfl
  have r2 := at_inst378 (s := u2) e fr8 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+96,8)]⟩] u2 u3 at r2
  rw [p2,loc32] at r2
  obtain ⟨fr32,mem32⟩ := store_at e fr8 (t := u3) (w := dst) wr32
    (by rw [← loc32,← dest];rfl)
  have p3 : u3.rip = a.b.entry + 383 := by
    change u2.rip + 5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst383 u3
  have r3 := at_inst383 (s := u3) e fr32 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry + 388 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst388 u4
  have r4 := at_inst388 (s := u4) e fr32 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry + 393 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst393 u5
  have r5 := at_inst393 (s := u5) e fr32 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry + 398 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc];rfl
  have bd : bodyStart os.profile = 64 := by cases os <;> rfl
  have bank' := bank.prepareValue (j := .error) (dst := dst) (u := bytes u1.mem) (v := bytes u2.mem)
    (w := bytes u3.mem) g room (by rw [VarField.input,localPtr,bd];exact mem0)
    (by rw [VarField.cap,localPtr,bd];exact mem8) (by rw [bd];exact mem32)
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨fr32,p6,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank',
    List.mem_cons_of_mem _ (.head _),room.fresh dst,?_,?_,?_⟩
  · change s.regs.rsp+64 = _
    rw [h.sp,VarField.input,localPtr,bd];rfl
  · change s.regs.rsp+72 = _
    rw [h.sp,VarField.cap,localPtr,bd];rfl
  · change s.regs.rsp+80 = _
    rw [h.sp,VarField.out,localPtr,bd];rfl

def stageOffsetLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+749,5,[(.write,cell pr b 64,8)]⟩,
   ⟨b.entry+754,9,[(.write,cell pr b 72,8)]⟩,
   ⟨b.entry+763,5,[(.write,cell pr b 96,8)]⟩,
   ⟨b.entry+768,5,[]⟩,
   ⟨b.entry+773,5,[]⟩,
   ⟨b.entry+778,5,[]⟩]

theorem stageOffsetScope (e : Loaded l a) : Scoped os.profile a.b (stageOffsetLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 749)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 64,8)) (g.cellWrite (i := 64) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 754)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 72,8)) (g.cellWrite (i := 72) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 763)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (g.cellWrite (i := 96) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 768)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 773)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 778)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageOffset (e : Loaded l a) (h : Active a s 749 n)
    (bank : Installed os.profile a.b m (bytes s.mem) xs) (room : putRoom os.profile xs)
    {dst : Address} (dest : s.regs.rdi = dst)
    (num : s.regs.rsi = (VarField.offset.number a.b).toBitVec) :
    ∃ t, Path engine os.profile a.b (stageOffsetLog os.profile a.b) s t ∧
      BeforePut a m n (putSaved os.profile dst xs) .offset t := by
  have g := e.geometry
  have p0 : s.rip = a.b.entry + 749 := h.pc
  let u1 := inst749 s
  have wr0 := g.cellWrite (i := 64) (by cases os <;> decide)
  have loc0 : s.regs.rsp+64 = cell os.profile a.b 64 := by
    change s.regs.rsp+64 = _
    rw [h.sp];rfl
  have r0 := at_inst749 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+64,8)]⟩] s u1 at r0
  rw [p0,loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := (VarField.offset.number a.b).toBitVec) wr0
    (by rw [← loc0,← num];rfl)
  have p1 : u1.rip = a.b.entry + 754 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst754 u1
  have wr8 := g.cellWrite (i := 72) (by cases os <;> decide)
  have loc8 : u1.regs.rsp+72 = cell os.profile a.b 72 := by
    change s.regs.rsp+72 = _
    rw [h.sp];rfl
  have r1 := at_inst754 (s := u1) e fr0 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,9,[(.write,u1.regs.rsp+72,8)]⟩] u1 u2 at r1
  rw [p1,loc8] at r1
  obtain ⟨fr8,mem8⟩ := store_at e fr0 (t := u2) (w := 8) wr8
    (by rw [← loc8];rfl)
  have p2 : u2.rip = a.b.entry + 763 := by
    change u1.rip + 9 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst763 u2
  have wr32 := g.cellWrite (i := 96) (by cases os <;> decide)
  have loc32 : u2.regs.rsp+96 = cell os.profile a.b 96 := by
    change s.regs.rsp+96 = _
    rw [h.sp];rfl
  have r2 := at_inst763 (s := u2) e fr8 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+96,8)]⟩] u2 u3 at r2
  rw [p2,loc32] at r2
  obtain ⟨fr32,mem32⟩ := store_at e fr8 (t := u3) (w := dst) wr32
    (by rw [← loc32,← dest];rfl)
  have p3 : u3.rip = a.b.entry + 768 := by
    change u2.rip + 5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst768 u3
  have r3 := at_inst768 (s := u3) e fr32 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry + 773 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst773 u4
  have r4 := at_inst773 (s := u4) e fr32 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry + 778 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst778 u5
  have r5 := at_inst778 (s := u5) e fr32 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry + 783 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc];rfl
  have bd : bodyStart os.profile = 64 := by cases os <;> rfl
  have bank' := bank.prepareValue (j := .offset) (dst := dst) (u := bytes u1.mem) (v := bytes u2.mem)
    (w := bytes u3.mem) g room (by rw [VarField.input,localPtr,bd];exact mem0)
    (by rw [VarField.cap,localPtr,bd];exact mem8) (by rw [bd];exact mem32)
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨fr32,p6,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank',
    List.mem_cons_of_mem _ (.head _),room.fresh dst,?_,?_,?_⟩
  · change s.regs.rsp+64 = _
    rw [h.sp,VarField.input,localPtr,bd];rfl
  · change s.regs.rsp+72 = _
    rw [h.sp,VarField.cap,localPtr,bd];rfl
  · change s.regs.rsp+80 = _
    rw [h.sp,VarField.out,localPtr,bd];rfl

end Quic.FramesOut.X86_64
