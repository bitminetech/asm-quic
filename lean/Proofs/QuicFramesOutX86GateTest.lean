import Proofs.QuicFramesOutX86GateTestSites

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

open Quic.StreamFree.Registered (wordAt)

def cryptoGateTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+666,5,[(.read,cell p b 120,8)]⟩,
   ⟨b.entry+671,3,[]⟩,
   ⟨b.entry+674,6,[]⟩]

theorem cryptoGateTestScope (e : Loaded l a) : Scoped os.profile a.b (cryptoGateTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 666)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 120,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 120) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 671)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 674)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem cryptoGateTest (e : Loaded l a) (h : Active a s 666 n) {v : Address}
    (answer : wordAt (bytes s.mem) (localPtr os.profile a.b 56) = v) :
    ∃ t, Path engine os.profile a.b (cryptoGateTestLog os.profile a.b) s t ∧ t.mem = s.mem ∧ t.regs.rax = v ∧
      Active a t (if v = 0 then 1029 else 680) n := by
  have g := e.geometry
  have addr : localPtr os.profile a.b 56 = cell os.profile a.b 120 := by cases os <;> rfl
  have loc : s.regs.rsp+120 = cell os.profile a.b 120 := by
    rw [h.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+120) = v := by
    rw [loc,← addr,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.stack (g.gateLocalInside (off := 56) (by decide) (by decide))),answer]
  let r := inst666 s
  have r0 := at_inst666 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+120,8)]⟩] s r at r0
  rw [h.pc,loc] at r0
  have pc : r.rip = a.b.entry+671 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let u := inst671 r
  have r1 := at_inst671 (s := r) e h.frame h.live pc
  change Path engine os.profile a.b [⟨r.rip,3,[]⟩] r u at r1
  rw [pc] at r1
  have p1 : u.rip = a.b.entry+674 := by
    change r.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have r2 := at_inst674 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (cryptoGateTestLog os.profile a.b) s (inst674 u) := by
    simpa [observe,p1,cryptoGateTestLog] using r0.append (r1.append r2)
  have flag : Cc.e.eval u.flags = decide (v = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rsp+120)) r.undefBit.1 s.flags) = _
    rw [value,logicZero]
  rw [inst674,flag] at path
  by_cases take : v = 0
  · have target : u.rip+6+349 = a.b.entry+1029 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1029) = true := (e.executable _ (g.site (d := 1029) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+6 = a.b.entry+680 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def pingGateTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1199,5,[(.read,cell p b 120,8)]⟩,
   ⟨b.entry+1204,3,[]⟩,
   ⟨b.entry+1207,2,[]⟩]

theorem pingGateTestScope (e : Loaded l a) : Scoped os.profile a.b (pingGateTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1199)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 120,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 120) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1204)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1207)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem pingGateTest (e : Loaded l a) (h : Active a s 1199 n) {v : Address}
    (answer : wordAt (bytes s.mem) (localPtr os.profile a.b 56) = v) :
    ∃ t, Path engine os.profile a.b (pingGateTestLog os.profile a.b) s t ∧ t.mem = s.mem ∧ t.regs.rax = v ∧
      Active a t (if v = 0 then 1242 else 1209) n := by
  have g := e.geometry
  have addr : localPtr os.profile a.b 56 = cell os.profile a.b 120 := by cases os <;> rfl
  have loc : s.regs.rsp+120 = cell os.profile a.b 120 := by
    rw [h.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+120) = v := by
    rw [loc,← addr,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.stack (g.gateLocalInside (off := 56) (by decide) (by decide))),answer]
  let r := inst1199 s
  have r0 := at_inst1199 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+120,8)]⟩] s r at r0
  rw [h.pc,loc] at r0
  have pc : r.rip = a.b.entry+1204 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let u := inst1204 r
  have r1 := at_inst1204 (s := r) e h.frame h.live pc
  change Path engine os.profile a.b [⟨r.rip,3,[]⟩] r u at r1
  rw [pc] at r1
  have p1 : u.rip = a.b.entry+1207 := by
    change r.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have r2 := at_inst1207 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (pingGateTestLog os.profile a.b) s (inst1207 u) := by
    simpa [observe,p1,pingGateTestLog] using r0.append (r1.append r2)
  have flag : Cc.e.eval u.flags = decide (v = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rsp+120)) r.undefBit.1 s.flags) = _
    rw [value,logicZero]
  rw [inst1207,flag] at path
  by_cases take : v = 0
  · have target : u.rip+2+33 = a.b.entry+1242 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1242) = true := (e.executable _ (g.site (d := 1242) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+2 = a.b.entry+1209 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
