import Proofs.QuicStreamOutX86Active

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu} {n : Nat}

def flagResetLog (b : Buffers) : List Event :=
  [⟨b.entry+118,8,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+126,6,[]⟩]

theorem flagResetScope (e : Loaded l a) : Scoped os.profile a.b (flagResetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 118)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 126)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagReset (e : Loaded l a) (h : Active a s 118 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagResetLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 512 = 0 then 404 else 132) n := by
  have p0 : s.rip = a.b.entry + 118 := h.pc
  have value : s.mem.readSize .q (s.regs.rbp+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst118 s
  have r0 := at_inst118 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbp+48,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry + 126 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst126 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 (inst126 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (flagResetLog a.b) s (inst126 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 512 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 512) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst126,branch] at path
  by_cases chosen : flags &&& 512 = 0
  · have target : u1.rip+6+272 = a.b.entry+404 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+404) = true :=
      (e.executable _ (e.geometry.site (d := 404) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+6 = a.b.entry+132 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def roomResetLog (b : Buffers) : List Event :=
  [⟨b.entry+132,3,[]⟩,
   ⟨b.entry+135,3,[]⟩,
   ⟨b.entry+138,4,[]⟩,
   ⟨b.entry+142,6,[]⟩]

theorem roomResetScope (e : Loaded l a) : Scoped os.profile a.b (roomResetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 135)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 138)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 142)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomReset (e : Loaded l a) (h : Active a s 132 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomResetLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 25 then 404 else 148) n := by
  have p0 : s.rip = a.b.entry + 132 := h.pc
  let u1 := inst132 s
  have r0 := at_inst132 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 135 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst135 u1
  have r1 := at_inst135 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 138 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst138 u2
  have r2 := at_inst138 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 142 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst142 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 (inst142 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (roomResetLog a.b) s (inst142 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.b.eval u3.flags = decide (a.b.q.room - n < 25) := by
    change Cc.b.eval (Flags.sub .q (s.regs.r13-s.regs.r12) 25 u2.flags) = _
    rw [below,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst142,branch] at path
  by_cases chosen : a.b.q.room - n < 25
  · have target : u3.rip+6+256 = a.b.entry+404 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+404) = true :=
      (e.executable _ (e.geometry.site (d := 404) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+148 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def flagStopLog (b : Buffers) : List Event :=
  [⟨b.entry+404,8,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+412,6,[]⟩]

theorem flagStopScope (e : Loaded l a) : Scoped os.profile a.b (flagStopLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 404)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 412)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagStop (e : Loaded l a) (h : Active a s 404 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagStopLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 1024 = 0 then 640 else 418) n := by
  have p0 : s.rip = a.b.entry + 404 := h.pc
  have value : s.mem.readSize .q (s.regs.rbp+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst404 s
  have r0 := at_inst404 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbp+48,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry + 412 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst412 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 (inst412 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (flagStopLog a.b) s (inst412 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 1024 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 1024) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst412,branch] at path
  by_cases chosen : flags &&& 1024 = 0
  · have target : u1.rip+6+222 = a.b.entry+640 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+640) = true :=
      (e.executable _ (e.geometry.site (d := 640) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+6 = a.b.entry+418 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def roomStopLog (b : Buffers) : List Event :=
  [⟨b.entry+418,3,[]⟩,
   ⟨b.entry+421,3,[]⟩,
   ⟨b.entry+424,4,[]⟩,
   ⟨b.entry+428,6,[]⟩]

theorem roomStopScope (e : Loaded l a) : Scoped os.profile a.b (roomStopLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 418)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 421)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomStop (e : Loaded l a) (h : Active a s 418 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomStopLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 17 then 640 else 434) n := by
  have p0 : s.rip = a.b.entry + 418 := h.pc
  let u1 := inst418 s
  have r0 := at_inst418 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 421 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst421 u1
  have r1 := at_inst421 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 424 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst424 u2
  have r2 := at_inst424 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 428 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst428 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 (inst428 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (roomStopLog a.b) s (inst428 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.b.eval u3.flags = decide (a.b.q.room - n < 17) := by
    change Cc.b.eval (Flags.sub .q (s.regs.r13-s.regs.r12) 17 u2.flags) = _
    rw [below,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst428,branch] at path
  by_cases chosen : a.b.q.room - n < 17
  · have target : u3.rip+6+206 = a.b.entry+640 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+640) = true :=
      (e.executable _ (e.geometry.site (d := 640) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+434 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def flagCreditLog (b : Buffers) : List Event :=
  [⟨b.entry+640,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+644,6,[]⟩,
   ⟨b.entry+650,6,[]⟩]

theorem flagCreditScope (e : Loaded l a) : Scoped os.profile a.b (flagCreditLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 640)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 644)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 650)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagCredit (e : Loaded l a) (h : Active a s 640 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagCreditLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 4096 = 0 then 893 else 656) n ∧ t.regs.rax = flags := by
  have p0 : s.rip = a.b.entry + 640 := h.pc
  have value : s.mem.readSize .q (s.regs.rbp+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst640 s
  have r0 := at_inst640 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+48,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry + 644 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst644 u1
  have r1 := at_inst644 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 650 := by
    change u1.rip + 6 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst650 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 (inst650 u2) at r2
  rw [p2] at r2
  have path : Path engine os.profile a.b (flagCreditLog a.b) s (inst650 u2) :=
    r0.append (r1.append (r2))
  have branch : Cc.e.eval u2.flags = decide (flags &&& 4096 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 4096) u1.undefBit.1 u1.flags) = _
    rw [logicZero,value]
  rw [inst650,branch] at path
  by_cases chosen : flags &&& 4096 = 0
  · have target : u2.rip+6+237 = a.b.entry+893 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+893) = true :=
      (e.executable _ (e.geometry.site (d := 893) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,value⟩
  · have target : u2.rip+6 = a.b.entry+656 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,value⟩

def rxCreditLog (b : Buffers) : List Event :=
  [⟨b.entry+656,6,[]⟩,
   ⟨b.entry+662,6,[]⟩]

theorem rxCreditScope (e : Loaded l a) : Scoped os.profile a.b (rxCreditLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 656)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 662)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rxCredit (e : Loaded l a) (h : Active a s 656 n) {flags : Address}
    (data : s.regs.rax = flags) :
    ∃ t, Path engine os.profile a.b (rxCreditLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 256 ≠ 0 then 885 else 668) n := by
  have p0 : s.rip = a.b.entry + 656 := h.pc
  let u1 := inst656 s
  have r0 := at_inst656 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,6,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 662 := by
    change s.rip + 6 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst662 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 (inst662 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (rxCreditLog a.b) s (inst662 u1) :=
    r0.append (r1)
  have branch : Cc.ne.eval u1.flags = decide (flags &&& 256 ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q (s.regs.rax &&& 256) s.undefBit.1 s.flags) = _
    rw [logicNonzero,data]
  rw [inst662,branch] at path
  by_cases chosen : flags &&& 256 ≠ 0
  · have target : u1.rip+6+217 = a.b.entry+885 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+885) = true :=
      (e.executable _ (e.geometry.site (d := 885) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+6 = a.b.entry+668 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def roomCreditLog (b : Buffers) : List Event :=
  [⟨b.entry+668,3,[]⟩,
   ⟨b.entry+671,3,[]⟩,
   ⟨b.entry+674,4,[]⟩,
   ⟨b.entry+678,6,[]⟩]

theorem roomCreditScope (e : Loaded l a) : Scoped os.profile a.b (roomCreditLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 668)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 671)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 674)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 678)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomCredit (e : Loaded l a) (h : Active a s 668 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomCreditLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 17 then 893 else 684) n := by
  have p0 : s.rip = a.b.entry + 668 := h.pc
  let u1 := inst668 s
  have r0 := at_inst668 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 671 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst671 u1
  have r1 := at_inst671 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 674 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst674 u2
  have r2 := at_inst674 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 678 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst678 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 (inst678 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (roomCreditLog a.b) s (inst678 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.b.eval u3.flags = decide (a.b.q.room - n < 17) := by
    change Cc.b.eval (Flags.sub .q (s.regs.r13-s.regs.r12) 17 u2.flags) = _
    rw [below,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst678,branch] at path
  by_cases chosen : a.b.q.room - n < 17
  · have target : u3.rip+6+209 = a.b.entry+893 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+893) = true :=
      (e.executable _ (e.geometry.site (d := 893) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+684 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.StreamOut.X86_64
