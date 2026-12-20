import Proofs.QuicStreamOutX86DataSites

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

def resetFlagLog (b : Buffers) : List Event :=
  [⟨b.entry+893,8,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+901,6,[]⟩]

theorem resetFlagScope (e : Loaded l a) : Scoped os.profile a.b (resetFlagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 893)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 901)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resetFlag (e : Loaded l a) (h : Active a s 893 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (resetFlagLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 2048 ≠ 0 then 1339 else 907) n := by
  have p0 : s.rip = a.b.entry + 893 := h.pc
  have value : s.mem.readSize .q (s.regs.rbp+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst893 s
  have r0 := at_inst893 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbp+48,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry + 901 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst901 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 (inst901 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (resetFlagLog a.b) s (inst901 u1) :=
    r0.append (r1)
  have branch : Cc.ne.eval u1.flags = decide (flags &&& 2048 ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 2048) s.undefBit.1 s.flags) = _
    rw [logicNonzero,value]
  rw [inst901,branch] at path
  by_cases chosen : flags &&& 2048 ≠ 0
  · have target : u1.rip+6+432 = a.b.entry+1339 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1339) = true :=
      (e.executable _ (e.geometry.site (d := 1339) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+6 = a.b.entry+907 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def retryFlagLog (b : Buffers) : List Event :=
  [⟨b.entry+1011,8,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+1019,2,[]⟩]

theorem retryFlagScope (e : Loaded l a) : Scoped os.profile a.b (retryFlagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1011)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 1019)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retryFlag (e : Loaded l a) (h : Active a s 1011 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (retryFlagLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 128 = 0 then 1057 else 1021) n := by
  have p0 : s.rip = a.b.entry + 1011 := h.pc
  have value : s.mem.readSize .q (s.regs.rbp+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst1011 s
  have r0 := at_inst1011 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbp+48,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry + 1019 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst1019 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst1019 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (retryFlagLog a.b) s (inst1019 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 128 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 128) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst1019,branch] at path
  by_cases chosen : flags &&& 128 = 0
  · have target : u1.rip+2+36 = a.b.entry+1057 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1057) = true :=
      (e.executable _ (e.geometry.site (d := 1057) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+1021 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.StreamOut.X86_64
