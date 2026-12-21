import Proofs.QuicFramesOutARM64PingMaskSites

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def maskedPing (flags : UInt64) := (flags &&& ~~~8192).toBitVec

def clearPendingPingLog (b : Buffers) : List Event :=
  [⟨b.entry+1136,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+1140,4,[]⟩,
   ⟨b.entry+1144,4,[(.write,b.connection+72,8)]⟩]

theorem clearPendingPingScope (e : Loaded l a) : Scoped os.profile a.b (clearPendingPingLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.connection+72) 8 := .inl (Field.valid g .flags)
  have wr : writes os.profile a.b (a.b.connection+72) 8 := Field.write a.b os.profile .flags
  refine Scoped.cons (g.observed (d := 1136)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 1140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1144)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
  exact .empty

theorem clearPendingPingControl (e : Loaded l a) (h : Active a s 1136 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearPendingPingLog a.b) s t ∧
      Active a t 1148 n ∧
      Installed os.profile a.b (written m (a.b.connection+72) (maskedPing flags)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have hit := (Field.valid g .flags)
  have fit := subvalid g.state hit
  have value : s.mem.read64 (a.b.connection+72) = flags.toBitVec :=
    (Quic.TPWrite.ARM64.read_word _ _ fit).trans ((bank.arenaWord g hit).trans data)
  have wr : writes os.profile a.b (a.b.connection+72) 8 := Field.write a.b os.profile .flags
  let u := inst1136 s
  let v := inst1140 u
  let t := inst1144 v
  have p0 : s.pc = a.b.entry+1136 := h.pc
  have p1 : u.pc = a.b.entry+1140 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+1144 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have pc : t.pc = a.b.entry+1148 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r0 := at_inst1136 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.connection];exact .inl (Field.valid g .flags)))
  have r1 := at_inst1140 (s := u) e h.frame h.live p1
  have r2 := at_inst1144 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [show reg v 19 = a.b.connection from h.connection];exact wr))
  have path : Path engine os.profile a.b (clearPendingPingLog a.b) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+1136,4,[(.read,reg s 19+72,8)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+1144,4,[(.write,reg s 19+72,8)]⟩] v t at r2
    rw [h.connection] at r0 r2
    exact r0.append (r1.append r2)
  have store : t.mem = s.mem.write64 (a.b.connection+72) (maskedPing flags) := by
    change s.mem.write64 (reg s 19+72) (s.mem.read64 (reg s 19+72) &&& 18446744073709543423) = _
    rw [h.connection,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank.writeState g hit mem⟩

def maskedProbe (flags : UInt64) := (flags &&& ~~~8).toBitVec

def clearProbeLog (b : Buffers) : List Event :=
  [⟨b.entry+1148,4,[(.read,b.sprec,8)]⟩,
   ⟨b.entry+1152,4,[]⟩,
   ⟨b.entry+1156,4,[(.write,b.sprec,8)]⟩]

theorem clearProbeScope (e : Loaded l a) : Scoped os.profile a.b (clearProbeLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.sprec) 8 := .inl (Field.valid g .keys)
  have wr : writes os.profile a.b (a.b.sprec) 8 := Field.write a.b os.profile .keys
  refine Scoped.cons (g.observed (d := 1148)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.sprec,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 1152)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1156)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.sprec,8)) wr)) ?_
  exact .empty

theorem clearProbeControl (e : Loaded l a) (h : Active a s 1148 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (data : wordAt m (a.b.sprec) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearProbeLog a.b) s t ∧
      Active a t 1160 n ∧
      Installed os.profile a.b (written m (a.b.sprec) (maskedProbe flags)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have hit := (Field.valid g .keys)
  have fit := subvalid g.state hit
  have value : s.mem.read64 a.b.sprec = flags.toBitVec :=
    (Quic.TPWrite.ARM64.read_word _ _ fit).trans ((bank.arenaWord g hit).trans data)
  have wr : writes os.profile a.b (a.b.sprec) 8 := Field.write a.b os.profile .keys
  let u := inst1148 s
  let v := inst1152 u
  let t := inst1156 v
  have p0 : s.pc = a.b.entry+1148 := h.pc
  have p1 : u.pc = a.b.entry+1152 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+1156 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have pc : t.pc = a.b.entry+1160 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r0 := at_inst1148 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.sprec];exact .inl (Field.valid g .keys)))
  have r1 := at_inst1152 (s := u) e h.frame h.live p1
  have r2 := at_inst1156 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [show reg v 26 = a.b.sprec from h.sprec];exact wr))
  have path : Path engine os.profile a.b (clearProbeLog a.b) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+1148,4,[(.read,reg s 26,8)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+1156,4,[(.write,reg s 26,8)]⟩] v t at r2
    rw [h.sprec] at r0 r2
    exact r0.append (r1.append r2)
  have store : t.mem = s.mem.write64 (a.b.sprec) (maskedProbe flags) := by
    change s.mem.write64 (reg s 26) (s.mem.read64 (reg s 26) &&& 18446744073709551607) = _
    rw [h.sprec,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank.writeState g hit mem⟩

end Quic.FramesOut.ARM64
