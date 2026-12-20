import Proofs.QuicStreamOutClear
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86ClearSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

def clearPC : Control → Nat
  | .reset => 356
  | .stop => 592
  | .credit => 885

def afterClear : Control → Nat
  | .reset => 364
  | .stop => 600
  | .credit => 893

def clearLog (b : Buffers) : Control → List Event
  | .reset =>
    [⟨b.entry+356,8,[(.read,b.stream+48,8),(.write,b.stream+48,8)]⟩]
  | .stop =>
    [⟨b.entry+592,8,[(.read,b.stream+48,8),(.write,b.stream+48,8)]⟩]
  | .credit =>
    [⟨b.entry+885,8,[(.read,b.stream+48,8),(.write,b.stream+48,8)]⟩]

theorem clearScope (e : Loaded l a) (c : Control) : Scoped os.profile a.b (clearLog a.b c) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+48) 8 := .inl g.flagRange.1
  have wr := flagWrite os.profile a.b
  cases c
  · refine Scoped.cons (g.observed (d := 356) (by rw [size os];decide) (by decide) ?_) .empty
    intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  · refine Scoped.cons (g.observed (d := 592) (by rw [size os];decide) (by decide) ?_) .empty
    intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  · refine Scoped.cons (g.observed (d := 885) (by rw [size os];decide) (by decide) ?_) .empty
    intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr

theorem currentFlags (e : Loaded l a)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (data : wordAt m (a.b.stream+48) = flags.toBitVec) :
    guardWord a.b s = flags.toBitVec := by
  have valid := subvalid e.geometry.state e.geometry.flagRange.1
  exact (Quic.TPWrite.X86_64.read_word _ _ valid).trans (bank.flagValue e.geometry data)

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
  · let u := inst356 s
    have p0 : s.rip = a.b.entry+356 := h.pc
    have path := at_inst356 e h.frame h.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at path
    change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbp+48,8),(.write,s.regs.rbp+48,8)]⟩] s u at path
    rw [p0,h.stream] at path
    have pc : u.rip = a.b.entry+364 := by
      change s.rip+8 = _
      rw [p0,BitVec.add_assoc];rfl
    have store : u.mem = s.mem.writeSize .q (a.b.stream+48) (clearValue .reset flags) := by
      change s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709551103) = _
      rw [h.stream,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.cleared g mem⟩
  · let u := inst592 s
    have p0 : s.rip = a.b.entry+592 := h.pc
    have path := at_inst592 e h.frame h.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at path
    change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbp+48,8),(.write,s.regs.rbp+48,8)]⟩] s u at path
    rw [p0,h.stream] at path
    have pc : u.rip = a.b.entry+600 := by
      change s.rip+8 = _
      rw [p0,BitVec.add_assoc];rfl
    have store : u.mem = s.mem.writeSize .q (a.b.stream+48) (clearValue .stop flags) := by
      change s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709550591) = _
      rw [h.stream,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.cleared g mem⟩
  · let u := inst885 s
    have p0 : s.rip = a.b.entry+885 := h.pc
    have path := at_inst885 e h.frame h.live p0
    simp [observe,Ea.addr,Ea.offset,Regs.get] at path
    change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbp+48,8),(.write,s.regs.rbp+48,8)]⟩] s u at path
    rw [p0,h.stream] at path
    have pc : u.rip = a.b.entry+893 := by
      change s.rip+8 = _
      rw [p0,BitVec.add_assoc];rfl
    have store : u.mem = s.mem.writeSize .q (a.b.stream+48) (clearValue .credit flags) := by
      change s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709547519) = _
      rw [h.stream,value];rfl
    obtain ⟨frame,mem⟩ := store_at e h.frame wr store
    exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.cleared g mem⟩

end Quic.StreamOut.X86_64
