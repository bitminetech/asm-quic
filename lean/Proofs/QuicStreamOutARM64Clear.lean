import Proofs.QuicStreamOutClear
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutARM64GateImage
import Proofs.QuicStreamOutARM64ClearSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

def clearPC : Control → Nat
  | .reset => 328
  | .stop => 544
  | .credit => 804

def afterClear : Control → Nat
  | .reset => 340
  | .stop => 556
  | .credit => 816

def clearLog (b : Buffers) : Control → List Event
  | .reset =>
    [⟨b.entry+328,4,[(.read,b.stream+48,8)]⟩,
     ⟨b.entry+332,4,[]⟩,
     ⟨b.entry+336,4,[(.write,b.stream+48,8)]⟩]
  | .stop =>
    [⟨b.entry+544,4,[(.read,b.stream+48,8)]⟩,
     ⟨b.entry+548,4,[]⟩,
     ⟨b.entry+552,4,[(.write,b.stream+48,8)]⟩]
  | .credit =>
    [⟨b.entry+804,4,[(.read,b.stream+48,8)]⟩,
     ⟨b.entry+808,4,[]⟩,
     ⟨b.entry+812,4,[(.write,b.stream+48,8)]⟩]

theorem clearScope (e : Loaded l a) (c : Control) : Scoped os.profile a.b (clearLog a.b c) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+48) 8 := .inl g.flagRange.1
  have wr := flagWrite os.profile a.b
  cases c
  · refine Scoped.cons (g.observed (d := 328) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.stream+48,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 332) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 336) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,a.b.stream+48,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 544) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.stream+48,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 548) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 552) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,a.b.stream+48,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 804) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.stream+48,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 808) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 812) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,a.b.stream+48,8)) wr)) ?_
    exact .empty

theorem currentFlags (e : Loaded l a)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (data : wordAt m (a.b.stream+48) = flags.toBitVec) :
    guardWord a.b s = flags.toBitVec := by
  have valid := subvalid e.geometry.state e.geometry.flagRange.1
  exact (Quic.TPWrite.ARM64.read_word _ _ valid).trans (bank.flagValue e.geometry data)

theorem clearControl (e : Loaded l a) (c : Control) (h : Active a s (clearPC c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (data : wordAt m (a.b.stream+48) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearLog a.b c) s t ∧
      Active a t (afterClear c) n ∧
      Installed os.profile a.b (clearFlags a.b c flags m) (bytes t.mem) (controlSlots a) := by
  have g := e.geometry
  have value := currentFlags e bank data
  unfold guardWord at value
  have wr := flagWrite os.profile a.b
  cases c
  · let u := inst328 s
    let v := inst332 u
    let t := inst336 v
    have p0 : s.pc = a.b.entry+328 := h.pc
    have p1 : u.pc = a.b.entry+332 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : v.pc = a.b.entry+336 := by
      change u.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have pc : t.pc = a.b.entry+340 := by
      change v.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    have r0 := at_inst328 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.stream];exact .inl g.flagRange.1))
    have r1 := at_inst332 (s := u) e h.frame h.live p1
    have r2 := at_inst336 (s := v) e h.frame h.live p2
      (h.frame.write e _ _ (by rw [show reg v 20 = a.b.stream from h.stream];exact wr))
    have path : Path engine os.profile a.b (clearLog a.b .reset) s t := by
      change Path engine os.profile a.b [⟨a.b.entry+328,4,[(.read,reg s 20+48,8)]⟩] s u at r0
      change Path engine os.profile a.b [⟨a.b.entry+336,4,[(.write,reg s 20+48,8)]⟩] v t at r2
      rw [h.stream] at r0 r2
      exact r0.append (r1.append r2)
    have store : t.mem = s.mem.write64 (a.b.stream+48) (clearValue .reset flags) := by
      change s.mem.write64 (reg s 20+48) (s.mem.read64 (reg s 20+48) &&& 18446744073709551103) = _
      rw [h.stream,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,bank.cleared g mem⟩
  · let u := inst544 s
    let v := inst548 u
    let t := inst552 v
    have p0 : s.pc = a.b.entry+544 := h.pc
    have p1 : u.pc = a.b.entry+548 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : v.pc = a.b.entry+552 := by
      change u.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have pc : t.pc = a.b.entry+556 := by
      change v.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    have r0 := at_inst544 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.stream];exact .inl g.flagRange.1))
    have r1 := at_inst548 (s := u) e h.frame h.live p1
    have r2 := at_inst552 (s := v) e h.frame h.live p2
      (h.frame.write e _ _ (by rw [show reg v 20 = a.b.stream from h.stream];exact wr))
    have path : Path engine os.profile a.b (clearLog a.b .stop) s t := by
      change Path engine os.profile a.b [⟨a.b.entry+544,4,[(.read,reg s 20+48,8)]⟩] s u at r0
      change Path engine os.profile a.b [⟨a.b.entry+552,4,[(.write,reg s 20+48,8)]⟩] v t at r2
      rw [h.stream] at r0 r2
      exact r0.append (r1.append r2)
    have store : t.mem = s.mem.write64 (a.b.stream+48) (clearValue .stop flags) := by
      change s.mem.write64 (reg s 20+48) (s.mem.read64 (reg s 20+48) &&& 18446744073709550591) = _
      rw [h.stream,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,bank.cleared g mem⟩
  · let u := inst804 s
    let v := inst808 u
    let t := inst812 v
    have p0 : s.pc = a.b.entry+804 := h.pc
    have p1 : u.pc = a.b.entry+808 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : v.pc = a.b.entry+812 := by
      change u.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have pc : t.pc = a.b.entry+816 := by
      change v.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    have r0 := at_inst804 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.stream];exact .inl g.flagRange.1))
    have r1 := at_inst808 (s := u) e h.frame h.live p1
    have r2 := at_inst812 (s := v) e h.frame h.live p2
      (h.frame.write e _ _ (by rw [show reg v 20 = a.b.stream from h.stream];exact wr))
    have path : Path engine os.profile a.b (clearLog a.b .credit) s t := by
      change Path engine os.profile a.b [⟨a.b.entry+804,4,[(.read,reg s 20+48,8)]⟩] s u at r0
      change Path engine os.profile a.b [⟨a.b.entry+812,4,[(.write,reg s 20+48,8)]⟩] v t at r2
      rw [h.stream] at r0 r2
      exact r0.append (r1.append r2)
    have store : t.mem = s.mem.write64 (a.b.stream+48) (clearValue .credit flags) := by
      change s.mem.write64 (reg s 20+48) (s.mem.read64 (reg s 20+48) &&& 18446744073709547519) = _
      rw [h.stream,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,bank.cleared g mem⟩

end Quic.StreamOut.ARM64
