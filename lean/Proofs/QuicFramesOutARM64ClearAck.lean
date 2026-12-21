import Proofs.QuicFramesOutARM64AckTest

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

def maskedKeys (flags : UInt64) := (flags &&& ~~~16).toBitVec

def clearAckLog (b : Buffers) : List Event :=
  [⟨b.entry+240,4,[(.read,b.sprec,8)]⟩,
   ⟨b.entry+244,4,[]⟩,
   ⟨b.entry+248,4,[(.write,b.sprec,8)]⟩,
   ⟨b.entry+252,4,[]⟩]

theorem clearAckScope (e : Loaded l a) : Scoped os.profile a.b (clearAckLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.sprec) 8 := .inl (Field.valid g .keys)
  have wr : writes os.profile a.b (a.b.sprec) 8 := Field.write a.b os.profile .keys
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.sprec,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.sprec,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem clearAckControl (e : Loaded l a) (h : Active a s 240 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (data : wordAt m (a.b.sprec) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearAckLog a.b) s t ∧
      Active a t 564 n ∧
      Installed os.profile a.b (written m (a.b.sprec) (maskedKeys flags)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have hit := (Field.valid g .keys)
  have fit := subvalid g.state hit
  have value : s.mem.read64 a.b.sprec = flags.toBitVec :=
    (Quic.TPWrite.ARM64.read_word _ _ fit).trans ((bank.arenaWord g hit).trans data)
  have wr : writes os.profile a.b (a.b.sprec) 8 := Field.write a.b os.profile .keys
  let u := inst240 s
  let v := inst244 u
  let t := inst248 v
  have p0 : s.pc = a.b.entry+240 := h.pc
  have p1 : u.pc = a.b.entry+244 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+248 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have pc : t.pc = a.b.entry+252 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r0 := at_inst240 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.sprec];exact .inl (Field.valid g .keys)))
  have r1 := at_inst244 (s := u) e h.frame h.live p1
  have r2 := at_inst248 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [show reg v 26 = a.b.sprec from h.sprec];exact wr))
  have path : Path engine os.profile a.b ((clearAckLog a.b).take 3) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+240,4,[(.read,reg s 26,8)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+248,4,[(.write,reg s 26,8)]⟩] v t at r2
    rw [h.sprec] at r0 r2
    exact r0.append (r1.append r2)
  have store : t.mem = s.mem.write64 (a.b.sprec) (maskedKeys flags) := by
    change s.mem.write64 (reg s 26) (s.mem.read64 (reg s 26) &&& 18446744073709551599) = _
    rw [h.sprec,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  have jump := at_inst252 (s := t) e frame h.live pc
  have target : (inst252 t).pc = a.b.entry+564 := by
    change t.pc+312 = _
    rw [pc,BitVec.add_assoc];rfl
  exact ⟨_,path.append jump,⟨frame,target,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank.writeState g hit mem⟩

end Quic.FramesOut.ARM64
