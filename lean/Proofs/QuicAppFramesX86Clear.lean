import Proofs.QuicAppFramesClear
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86ClearSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {flags : UInt64} {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)

def clearPC : Flagged → Nat
  | .done => 137
  | .response => 271
  | .data => 622
  | .streams => 807

def afterClear : Flagged → Nat
  | .done => 142
  | .response => 279
  | .data => 630
  | .streams => 815

def clearLog (b : Buffers) : Flagged → List Event
  | .done =>
    [⟨b.entry+137,5,[(.read,b.connection+72,8),(.write,b.connection+72,8)]⟩]
  | .response =>
    [⟨b.entry+271,8,[(.read,b.connection+72,8),(.write,b.connection+72,8)]⟩]
  | .data =>
    [⟨b.entry+622,8,[(.read,b.connection+72,8),(.write,b.connection+72,8)]⟩]
  | .streams =>
    [⟨b.entry+807,8,[(.read,b.connection+72,8),(.write,b.connection+72,8)]⟩]

theorem clearScope (e : Loaded l a) (c : Flagged) : Scoped os.profile a.b (clearLog a.b c) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.connection+72) 8 := .inl g.flagRange.1
  have wr := flagWrite os.profile a.b
  cases c
  · refine Scoped.cons (g.observed (d := 137) (by rw [size os];decide) (by decide) ?_) .empty
    intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  · refine Scoped.cons (g.observed (d := 271) (by rw [size os];decide) (by decide) ?_) .empty
    intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  · refine Scoped.cons (g.observed (d := 622) (by rw [size os];decide) (by decide) ?_) .empty
    intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  · refine Scoped.cons (g.observed (d := 807) (by rw [size os];decide) (by decide) ?_) .empty
    intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr

theorem currentFlags (e : Loaded l a)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    guardWord a.b s = flags.toBitVec := by
  have valid := subvalid e.geometry.state e.geometry.flagRange.1
  exact (Quic.TPWrite.X86_64.read_word _ _ valid).trans (bank.flagValue e.geometry data)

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
  · let u := inst137 s
    have p0 : s.rip = a.b.entry+137 := h.pc
    have path := at_inst137 e h.frame h.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at path
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rbx+72,8),(.write,s.regs.rbx+72,8)]⟩] s u at path
    rw [p0,h.connection] at path
    have pc : u.rip = a.b.entry+142 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have store : u.mem = s.mem.writeSize .q (a.b.connection+72) (clearValue .done flags) := by
      change s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551551) = _
      rw [h.connection,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.cleared g mem⟩
  · let u := inst271 s
    have p0 : s.rip = a.b.entry+271 := h.pc
    have path := at_inst271 e h.frame h.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at path
    change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8),(.write,s.regs.rbx+72,8)]⟩] s u at path
    rw [p0,h.connection] at path
    have pc : u.rip = a.b.entry+279 := by
      change s.rip+8 = _
      rw [p0,BitVec.add_assoc];rfl
    have store : u.mem = s.mem.writeSize .q (a.b.connection+72) (clearValue .response flags) := by
      change s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709535231) = _
      rw [h.connection,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.cleared g mem⟩
  · let u := inst622 s
    have p0 : s.rip = a.b.entry+622 := h.pc
    have path := at_inst622 e h.frame h.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at path
    change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8),(.write,s.regs.rbx+72,8)]⟩] s u at path
    rw [p0,h.connection] at path
    have pc : u.rip = a.b.entry+630 := by
      change s.rip+8 = _
      rw [p0,BitVec.add_assoc];rfl
    have store : u.mem = s.mem.writeSize .q (a.b.connection+72) (clearValue .data flags) := by
      change s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551487) = _
      rw [h.connection,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.cleared g mem⟩
  · let u := inst807 s
    have p0 : s.rip = a.b.entry+807 := h.pc
    have path := at_inst807 e h.frame h.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at path
    change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8),(.write,s.regs.rbx+72,8)]⟩] s u at path
    rw [p0,h.connection] at path
    have pc : u.rip = a.b.entry+815 := by
      change s.rip+8 = _
      rw [p0,BitVec.add_assoc];rfl
    have store : u.mem = s.mem.writeSize .q (a.b.connection+72) (clearValue .streams flags) := by
      change s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709551359) = _
      rw [h.connection,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.cleared g mem⟩

end Quic.AppFrames.X86_64
