import Proofs.QuicFrameAckARM64Position
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64ResultSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

variable {s : Arm64.State}

def successLog (b : Buffers) : List Event :=
  [⟨b.entry+584,4,[]⟩,
   ⟨b.entry+588,4,[]⟩]

theorem successScope (e : Loaded l a) : Scoped os.profile a.b (successLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 584)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 588)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem returnSuccess (e : Loaded l a) (h : AtResult a s 584) {next : Address}
    (cur : reg s 20 = a.b.packet+next)
    (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      ((successLog a.b ++ (positionLog os a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b))).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next 0 := by
  have p0 := h.pc
  have r0 := at_inst584 (s := s) e h.frame h.live p0
  let u1 := inst584 s
  have p1 : u1.pc = a.b.entry+588 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+584,4,[]⟩] s u1 at r0
  have r1 := at_inst588 (s := u1) e h.frame h.live p1
  let u2 := inst588 u1
  have p2 : u2.pc = a.b.entry+604 := by
    change u1.pc+16 = _
    rw [p1,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+588,4,[]⟩] u1 u2 at r1
  have ready : AtResult a u2 604 := ⟨h.frame,p2,h.sp,h.live,h.ambient,h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := returnPosition e ready (next := next) (err := 0)
    cur rfl c
  have path : Path engine os.profile a.b (successLog a.b) s u2 := r0.append (r1)
  rw [List.map_append]
  exact ⟨t,(Route.block path (successScope e)).append tail,abi,status,out⟩

def malformedLog (b : Buffers) : List Event :=
  [⟨b.entry+592,4,[]⟩,
   ⟨b.entry+596,4,[]⟩]

theorem malformedScope (e : Loaded l a) : Scoped os.profile a.b (malformedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 592)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 596)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem returnMalformed (e : Loaded l a) (h : AtResult a s 592) {next : Address}
    (cur : reg s 20 = a.b.packet+next)
    (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      ((malformedLog a.b ++ (positionLog os a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b))).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next 7 := by
  have p0 := h.pc
  have r0 := at_inst592 (s := s) e h.frame h.live p0
  let u1 := inst592 s
  have p1 : u1.pc = a.b.entry+596 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+592,4,[]⟩] s u1 at r0
  have r1 := at_inst596 (s := u1) e h.frame h.live p1
  let u2 := inst596 u1
  have p2 : u2.pc = a.b.entry+604 := by
    change u1.pc+8 = _
    rw [p1,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+596,4,[]⟩] u1 u2 at r1
  have ready : AtResult a u2 604 := ⟨h.frame,p2,h.sp,h.live,h.ambient,h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := returnPosition e ready (next := next) (err := 7)
    cur rfl c
  have path : Path engine os.profile a.b (malformedLog a.b) s u2 := r0.append (r1)
  rw [List.map_append]
  exact ⟨t,(Route.block path (malformedScope e)).append tail,abi,status,out⟩

def violationLog (b : Buffers) : List Event :=
  [⟨b.entry+600,4,[]⟩]

theorem violationScope (e : Loaded l a) : Scoped os.profile a.b (violationLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 600)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem returnViolation (e : Loaded l a) (h : AtResult a s 600) {next : Address}
    (cur : reg s 20 = a.b.packet+next)
    (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      ((violationLog a.b ++ (positionLog os a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b))).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next 10 := by
  have p0 := h.pc
  have r0 := at_inst600 (s := s) e h.frame h.live p0
  let u1 := inst600 s
  have p1 : u1.pc = a.b.entry+604 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+600,4,[]⟩] s u1 at r0
  have ready : AtResult a u1 604 := ⟨h.frame,p1,h.sp,h.live,h.ambient,h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := returnPosition e ready (next := next) (err := 10)
    cur rfl c
  have path : Path engine os.profile a.b (violationLog a.b) s u1 := r0
  rw [List.map_append]
  exact ⟨t,(Route.block path (violationScope e)).append tail,abi,status,out⟩

end Quic.FrameAck.ARM64
