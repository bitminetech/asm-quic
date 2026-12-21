import Proofs.QuicFramesOutX86PingMaskSites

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

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def maskedPing (flags : UInt64) := (flags &&& ~~~8192).toBitVec

def clearPendingPingLog (b : Buffers) : List Event :=
  [⟨b.entry+1230,8,[(.read,b.connection+72,8),(.write,b.connection+72,8)]⟩]

theorem clearPendingPingScope (e : Loaded l a) : Scoped os.profile a.b (clearPendingPingLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.connection+72) 8 := .inl (Field.valid g .flags)
  have wr : writes os.profile a.b (a.b.connection+72) 8 := Field.write a.b os.profile .flags
  refine Scoped.cons (g.observed (d := 1230)
    (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  exact .empty

theorem clearPendingPingControl (e : Loaded l a) (h : Active a s 1230 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearPendingPingLog a.b) s t ∧
      Active a t 1238 n ∧
      Installed os.profile a.b (written m (a.b.connection+72) (maskedPing flags)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have hit := (Field.valid g .flags)
  have fit := subvalid g.state hit
  have value : s.mem.readSize .q (a.b.connection+72) = flags.toBitVec :=
    (Quic.TPWrite.X86_64.read_word _ _ fit).trans ((bank.arenaWord g hit).trans data)
  have wr : writes os.profile a.b (a.b.connection+72) 8 := Field.write a.b os.profile .flags
  let u := inst1230 s
  have p0 : s.rip = a.b.entry+1230 := h.pc
  have path := at_inst1230 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8),(.write,s.regs.rbx+72,8)]⟩] s u at path
  rw [p0,h.connection] at path
  have pc : u.rip = a.b.entry+1238 := by
    change s.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.writeSize .q (a.b.connection+72) (maskedPing flags) := by
    change s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) &&& 18446744073709543423) = _
    rw [h.connection,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.writeState g hit mem⟩

def maskedProbe (flags : UInt64) := (flags &&& ~~~8).toBitVec

def clearProbeLog (b : Buffers) : List Event :=
  [⟨b.entry+1238,4,[(.read,b.sprec,8),(.write,b.sprec,8)]⟩]

theorem clearProbeScope (e : Loaded l a) : Scoped os.profile a.b (clearProbeLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.sprec) 8 := .inl (Field.valid g .keys)
  have wr : writes os.profile a.b (a.b.sprec) 8 := Field.write a.b os.profile .keys
  refine Scoped.cons (g.observed (d := 1238)
    (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  exact .empty

theorem clearProbeControl (e : Loaded l a) (h : Active a s 1238 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (data : wordAt m (a.b.sprec) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearProbeLog a.b) s t ∧
      Active a t 1242 n ∧
      Installed os.profile a.b (written m (a.b.sprec) (maskedProbe flags)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have hit := (Field.valid g .keys)
  have fit := subvalid g.state hit
  have value : s.mem.readSize .q a.b.sprec = flags.toBitVec :=
    (Quic.TPWrite.X86_64.read_word _ _ fit).trans ((bank.arenaWord g hit).trans data)
  have wr : writes os.profile a.b (a.b.sprec) 8 := Field.write a.b os.profile .keys
  let u := inst1238 s
  have p0 : s.rip = a.b.entry+1238 := h.pc
  have path := at_inst1238 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.r14,8),(.write,s.regs.r14,8)]⟩] s u at path
  rw [p0,h.sprec] at path
  have pc : u.rip = a.b.entry+1242 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.writeSize .q (a.b.sprec) (maskedProbe flags) := by
    change s.mem.writeSize .q (s.regs.r14) (s.mem.readSize .q (s.regs.r14) &&& 18446744073709551607) = _
    rw [h.sprec,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨u,path,⟨frame,pc,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank.writeState g hit mem⟩

end Quic.FramesOut.X86_64
