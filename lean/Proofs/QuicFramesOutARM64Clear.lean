import Proofs.QuicFramesOutARM64ClearSites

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

def cleared (flags : UInt64) := (flags &&& ~~~512).toBitVec

def clearLog (b : Buffers) : List Event :=
  [⟨b.entry+548,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+552,4,[]⟩,
   ⟨b.entry+556,4,[(.write,b.connection+72,8)]⟩,
   ⟨b.entry+560,4,[]⟩]

theorem clearScope (e : Loaded l a) : Scoped os.profile a.b (clearLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.connection+72) 8 := .inl (flagRange g).1
  have wr : writes os.profile a.b (a.b.connection+72) 8 := Field.write a.b os.profile .flags
  refine Scoped.cons (g.observed (d := 548)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 552)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 556)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 560)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem clearControl (e : Loaded l a) (h : Active a s 548 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (clearLog a.b) s t ∧
      Active a t 1160 n ∧
      Installed os.profile a.b (written m (a.b.connection+72) (cleared flags)) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have hit := (flagRange g).1
  have fit := subvalid g.state hit
  have value : guardWord a.b s = flags.toBitVec :=
    (Quic.TPWrite.ARM64.read_word _ _ fit).trans ((bank.arenaWord g hit).trans data)
  unfold guardWord at value
  have wr : writes os.profile a.b (a.b.connection+72) 8 := Field.write a.b os.profile .flags
  let u := inst548 s
  let v := inst552 u
  let t := inst556 v
  have p0 : s.pc = a.b.entry+548 := h.pc
  have p1 : u.pc = a.b.entry+552 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+556 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have pc : t.pc = a.b.entry+560 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r0 := at_inst548 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.connection];exact .inl (flagRange g).1))
  have r1 := at_inst552 (s := u) e h.frame h.live p1
  have r2 := at_inst556 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [show reg v 19 = a.b.connection from h.connection];exact wr))
  have path : Path engine os.profile a.b ((clearLog a.b).take 3) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+548,4,[(.read,reg s 19+72,8)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+556,4,[(.write,reg s 19+72,8)]⟩] v t at r2
    rw [h.connection] at r0 r2
    exact r0.append (r1.append r2)
  have store : t.mem = s.mem.write64 (a.b.connection+72) (cleared flags) := by
    change s.mem.write64 (reg s 19+72) (s.mem.read64 (reg s 19+72) &&& 18446744073709551103) = _
    rw [h.connection,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  have jump := at_inst560 (s := t) e frame h.live pc
  have target : (inst560 t).pc = a.b.entry+1160 := by
    change t.pc+600 = _
    rw [pc,BitVec.add_assoc];rfl
  exact ⟨_,path.append jump,⟨frame,target,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank.writeState g hit mem⟩

end Quic.FramesOut.ARM64
