import Proofs.QuicOnOpenStreamARM64Installed

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

def newTest (p : Buffers) : List Event :=
  [⟨p.entry + 100, 4, []⟩]

theorem newTest_scope (e : Loaded load a) : Scoped os.profile a.b (newTest a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem newTest_0 (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 100) (value : reg s 0 = 0) :
    ∃ t, Runs a (newTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 104 ∧ reg t 0 = 0 := by
  have r := site25 e (c.atPC pc)
  let u := {s with pc := s.pc + 4}
  refine ⟨u,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,?_,value⟩
  · unfold opb50000a0 at r
    rw [value] at r
    exact r
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

theorem newTest_1 (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 100) (value : reg s 0 = 1) :
    ∃ t, Runs a (newTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 120 ∧ reg t 0 = 1 := by
  have r := site25 e (c.atPC pc)
  let u := {s with pc := s.pc + 20}
  refine ⟨u,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,?_,value⟩
  · unfold opb50000a0 at r
    rw [value] at r
    exact r
  · change s.pc + 20 = _
    rw [pc,BitVec.add_assoc]
    rfl

def appendTest (p : Buffers) : List Event :=
  [⟨p.entry + 148, 4, []⟩]

theorem appendTest_scope (e : Loaded load a) : Scoped os.profile a.b (appendTest a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appendTest_0 (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 148) (value : reg s 0 = 0) :
    ∃ t, Runs a (appendTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 152 ∧ reg t 0 = 0 := by
  have r := site37 e (c.atPC pc)
  let u := {s with pc := s.pc + 4}
  refine ⟨u,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,?_,value⟩
  · unfold opb50000e0 at r
    rw [value] at r
    exact r
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

theorem appendTest_1 (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 148) (value : reg s 0 = 1) :
    ∃ t, Runs a (appendTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 176 ∧ reg t 0 = 1 := by
  have r := site37 e (c.atPC pc)
  let u := {s with pc := s.pc + 28}
  refine ⟨u,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,?_,value⟩
  · unfold opb50000e0 at r
    rw [value] at r
    exact r
  · change s.pc + 28 = _
    rw [pc,BitVec.add_assoc]
    rfl

end Quic.OnOpenStream.ARM64
