import Proofs.QuicFrameAckX86Position
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86ResultSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

variable {s : Cpu}

def successLog (b : Buffers) : List Event :=
  [⟨b.entry+718,2,[]⟩,
   ⟨b.entry+720,2,[]⟩]

theorem successScope (e : Loaded l a) : Scoped os.profile a.b (successLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 718)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 720)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem returnSuccess (e : Loaded l a) (h : AtResult a s 718) {next : Address}
    (cur : s.regs.rbp = a.b.packet+next)
    (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      ((successLog a.b ++ (positionLog os a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b))).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next 0 := by
  have p0 := h.pc
  have r0 := at_inst718 (s := s) e h.frame h.live p0
  let u1 := inst718 s
  have p1 : u1.rip = a.b.entry+720 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u1 at r0
  rw [p0] at r0
  have r1 := at_inst720 (s := u1) e h.frame h.live p1
  have canon : canonical (a.b.entry+734) = true :=
    (e.executable _ (e.geometry.site (d := 734) (by rw [size os];decide))).2
  have tgt : u1.rip+2+12 = a.b.entry+734 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  unfold inst720 at r1
  erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
  let u2 := {u1 with rip := a.b.entry+734}
  have p2 : u2.rip = a.b.entry+734 := rfl
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have ready : AtResult a u2 734 := ⟨h.frame,p2,h.sp,h.live,h.ambient,h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := returnPosition e ready (next := next) (err := 0)
    cur rfl c
  have path : Path engine os.profile a.b (successLog a.b) s u2 := r0.append (r1)
  rw [List.map_append]
  exact ⟨t,(Route.block path (successScope e)).append tail,abi,status,out⟩

def malformedLog (b : Buffers) : List Event :=
  [⟨b.entry+722,5,[]⟩,
   ⟨b.entry+727,2,[]⟩]

theorem malformedScope (e : Loaded l a) : Scoped os.profile a.b (malformedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 722)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 727)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem returnMalformed (e : Loaded l a) (h : AtResult a s 722) {next : Address}
    (cur : s.regs.rbp = a.b.packet+next)
    (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      ((malformedLog a.b ++ (positionLog os a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b))).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next 7 := by
  have p0 := h.pc
  have r0 := at_inst722 (s := s) e h.frame h.live p0
  let u1 := inst722 s
  have p1 : u1.rip = a.b.entry+727 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u1 at r0
  rw [p0] at r0
  have r1 := at_inst727 (s := u1) e h.frame h.live p1
  have canon : canonical (a.b.entry+734) = true :=
    (e.executable _ (e.geometry.site (d := 734) (by rw [size os];decide))).2
  have tgt : u1.rip+2+5 = a.b.entry+734 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  unfold inst727 at r1
  erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
  let u2 := {u1 with rip := a.b.entry+734}
  have p2 : u2.rip = a.b.entry+734 := rfl
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have ready : AtResult a u2 734 := ⟨h.frame,p2,h.sp,h.live,h.ambient,h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := returnPosition e ready (next := next) (err := 7)
    cur rfl c
  have path : Path engine os.profile a.b (malformedLog a.b) s u2 := r0.append (r1)
  rw [List.map_append]
  exact ⟨t,(Route.block path (malformedScope e)).append tail,abi,status,out⟩

def violationLog (b : Buffers) : List Event :=
  [⟨b.entry+729,5,[]⟩]

theorem violationScope (e : Loaded l a) : Scoped os.profile a.b (violationLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 729)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem returnViolation (e : Loaded l a) (h : AtResult a s 729) {next : Address}
    (cur : s.regs.rbp = a.b.packet+next)
    (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      ((violationLog a.b ++ (positionLog os a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b))).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next 10 := by
  have p0 := h.pc
  have r0 := at_inst729 (s := s) e h.frame h.live p0
  let u1 := inst729 s
  have p1 : u1.rip = a.b.entry+734 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u1 at r0
  rw [p0] at r0
  have ready : AtResult a u1 734 := ⟨h.frame,p1,h.sp,h.live,h.ambient,h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := returnPosition e ready (next := next) (err := 10)
    cur rfl c
  have path : Path engine os.profile a.b (violationLog a.b) s u1 := r0
  rw [List.map_append]
  exact ⟨t,(Route.block path (violationScope e)).append tail,abi,status,out⟩

end Quic.FrameAck.X86_64
