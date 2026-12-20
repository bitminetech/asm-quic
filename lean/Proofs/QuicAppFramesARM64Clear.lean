import Proofs.QuicAppFramesClear
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64ClearSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {flags : UInt64} {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)

def clearPC : Flagged → Nat
  | .done => 148
  | .response => 268
  | .data => 564
  | .streams => 724

def afterClear : Flagged → Nat
  | .done => 160
  | .response => 280
  | .data => 576
  | .streams => 736

def clearLog (b : Buffers) : Flagged → List Event
  | .done =>
    [⟨b.entry+148,4,[(.read,b.connection+72,8)]⟩,
     ⟨b.entry+152,4,[]⟩,
     ⟨b.entry+156,4,[(.write,b.connection+72,8)]⟩]
  | .response =>
    [⟨b.entry+268,4,[(.read,b.connection+72,8)]⟩,
     ⟨b.entry+272,4,[]⟩,
     ⟨b.entry+276,4,[(.write,b.connection+72,8)]⟩]
  | .data =>
    [⟨b.entry+564,4,[(.read,b.connection+72,8)]⟩,
     ⟨b.entry+568,4,[]⟩,
     ⟨b.entry+572,4,[(.write,b.connection+72,8)]⟩]
  | .streams =>
    [⟨b.entry+724,4,[(.read,b.connection+72,8)]⟩,
     ⟨b.entry+728,4,[]⟩,
     ⟨b.entry+732,4,[(.write,b.connection+72,8)]⟩]

theorem clearScope (e : Loaded l a) (c : Flagged) : Scoped os.profile a.b (clearLog a.b c) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.connection+72) 8 := .inl g.flagRange.1
  have wr := flagWrite os.profile a.b
  cases c
  · refine Scoped.cons (g.observed (d := 148) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 152) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 156) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 268) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 272) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 276) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 564) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 568) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 572) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 724) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 728) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 732) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
    exact .empty

theorem currentFlags (e : Loaded l a)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    guardWord a.b s = flags.toBitVec := by
  have valid := subvalid e.geometry.state e.geometry.flagRange.1
  exact (Quic.TPWrite.ARM64.read_word _ _ valid).trans (bank.flagValue e.geometry data)

theorem clearControl (e : Loaded l a) (c : Flagged) (h : Active a s (clearPC c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearLog a.b c) s t ∧
      Active a t (afterClear c) n ∧
      Installed os.profile a.b (clearFlags a.b c flags m) (bytes t.mem) (controlSlots a) := by
  have g := e.geometry
  have value := currentFlags e bank data
  unfold guardWord at value
  have wr := flagWrite os.profile a.b
  cases c
  · let u := inst148 s
    let v := inst152 u
    let t := inst156 v
    have p0 : s.pc = a.b.entry+148 := h.pc
    have p1 : u.pc = a.b.entry+152 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : v.pc = a.b.entry+156 := by
      change u.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have pc : t.pc = a.b.entry+160 := by
      change v.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    have r0 := at_inst148 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.connection];exact .inl g.flagRange.1))
    have r1 := at_inst152 (s := u) e h.frame h.live p1
    have r2 := at_inst156 (s := v) e h.frame h.live p2
      (h.frame.write e _ _ (by rw [show reg v 19 = a.b.connection from h.connection];exact wr))
    have path : Path engine os.profile a.b (clearLog a.b .done) s t := by
      change Path engine os.profile a.b [⟨a.b.entry+148,4,[(.read,reg s 19+72,8)]⟩] s u at r0
      change Path engine os.profile a.b [⟨a.b.entry+156,4,[(.write,reg s 19+72,8)]⟩] v t at r2
      rw [h.connection] at r0 r2
      exact r0.append (r1.append r2)
    have store : t.mem = s.mem.write64 (a.b.connection+72) (clearValue .done flags) := by
      change s.mem.write64 (reg s 19+72) (s.mem.read64 (reg s 19+72) &&& 18446744073709551551) = _
      rw [h.connection,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank.cleared g mem⟩
  · let u := inst268 s
    let v := inst272 u
    let t := inst276 v
    have p0 : s.pc = a.b.entry+268 := h.pc
    have p1 : u.pc = a.b.entry+272 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : v.pc = a.b.entry+276 := by
      change u.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have pc : t.pc = a.b.entry+280 := by
      change v.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    have r0 := at_inst268 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.connection];exact .inl g.flagRange.1))
    have r1 := at_inst272 (s := u) e h.frame h.live p1
    have r2 := at_inst276 (s := v) e h.frame h.live p2
      (h.frame.write e _ _ (by rw [show reg v 19 = a.b.connection from h.connection];exact wr))
    have path : Path engine os.profile a.b (clearLog a.b .response) s t := by
      change Path engine os.profile a.b [⟨a.b.entry+268,4,[(.read,reg s 19+72,8)]⟩] s u at r0
      change Path engine os.profile a.b [⟨a.b.entry+276,4,[(.write,reg s 19+72,8)]⟩] v t at r2
      rw [h.connection] at r0 r2
      exact r0.append (r1.append r2)
    have store : t.mem = s.mem.write64 (a.b.connection+72) (clearValue .response flags) := by
      change s.mem.write64 (reg s 19+72) (s.mem.read64 (reg s 19+72) &&& 18446744073709535231) = _
      rw [h.connection,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank.cleared g mem⟩
  · let u := inst564 s
    let v := inst568 u
    let t := inst572 v
    have p0 : s.pc = a.b.entry+564 := h.pc
    have p1 : u.pc = a.b.entry+568 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : v.pc = a.b.entry+572 := by
      change u.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have pc : t.pc = a.b.entry+576 := by
      change v.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    have r0 := at_inst564 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.connection];exact .inl g.flagRange.1))
    have r1 := at_inst568 (s := u) e h.frame h.live p1
    have r2 := at_inst572 (s := v) e h.frame h.live p2
      (h.frame.write e _ _ (by rw [show reg v 19 = a.b.connection from h.connection];exact wr))
    have path : Path engine os.profile a.b (clearLog a.b .data) s t := by
      change Path engine os.profile a.b [⟨a.b.entry+564,4,[(.read,reg s 19+72,8)]⟩] s u at r0
      change Path engine os.profile a.b [⟨a.b.entry+572,4,[(.write,reg s 19+72,8)]⟩] v t at r2
      rw [h.connection] at r0 r2
      exact r0.append (r1.append r2)
    have store : t.mem = s.mem.write64 (a.b.connection+72) (clearValue .data flags) := by
      change s.mem.write64 (reg s 19+72) (s.mem.read64 (reg s 19+72) &&& 18446744073709551487) = _
      rw [h.connection,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank.cleared g mem⟩
  · let u := inst724 s
    let v := inst728 u
    let t := inst732 v
    have p0 : s.pc = a.b.entry+724 := h.pc
    have p1 : u.pc = a.b.entry+728 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : v.pc = a.b.entry+732 := by
      change u.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have pc : t.pc = a.b.entry+736 := by
      change v.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    have r0 := at_inst724 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.connection];exact .inl g.flagRange.1))
    have r1 := at_inst728 (s := u) e h.frame h.live p1
    have r2 := at_inst732 (s := v) e h.frame h.live p2
      (h.frame.write e _ _ (by rw [show reg v 19 = a.b.connection from h.connection];exact wr))
    have path : Path engine os.profile a.b (clearLog a.b .streams) s t := by
      change Path engine os.profile a.b [⟨a.b.entry+724,4,[(.read,reg s 19+72,8)]⟩] s u at r0
      change Path engine os.profile a.b [⟨a.b.entry+732,4,[(.write,reg s 19+72,8)]⟩] v t at r2
      rw [h.connection] at r0 r2
      exact r0.append (r1.append r2)
    have store : t.mem = s.mem.write64 (a.b.connection+72) (clearValue .streams flags) := by
      change s.mem.write64 (reg s 19+72) (s.mem.read64 (reg s 19+72) &&& 18446744073709551359) = _
      rw [h.connection,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank.cleared g mem⟩

end Quic.AppFrames.ARM64
