import Proofs.QuicStreamOutUpdate
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64ChargeSites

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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def publishFinLog (b : Buffers) : List Event :=
    [⟨b.entry+1204,4,[(.read,b.stream+48,8)]⟩,
     ⟨b.entry+1208,4,[]⟩,
     ⟨b.entry+1212,4,[(.write,b.stream+48,8)]⟩]

theorem publishFinScope (e : Loaded l a) : Scoped os.profile a.b (publishFinLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+48) 8 := .inl g.flagRange.1
  have wr := flagWrite os.profile a.b
  refine Scoped.cons (g.observed (d := 1204) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.stream+48,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 1208) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 1212) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,a.b.stream+48,8)) wr)) ?_
  exact .empty

theorem publishFin (e : Loaded l a) (src : DataAt a s 1204 q) :
    ∃ t, Path engine os.profile a.b (publishFinLog a.b) s t ∧
      DataAt a t 1216 (markFin q) := by
  have g := e.geometry
  have value := src.flags e
  unfold guardWord at value
  have wr := flagWrite os.profile a.b
  obtain ⟨h,m,bank,data⟩ := src
  let u := inst1204 s
  let v := inst1208 u
  let t := inst1212 v
  have p0 : s.pc = a.b.entry+1204 := h.pc
  have p1 : u.pc = a.b.entry+1208 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+1212 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have pc : t.pc = a.b.entry+1216 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r0 := at_inst1204 e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.stream];exact .inl g.flagRange.1))
  have r1 := at_inst1208 (s := u) e h.frame h.live p1
  have r2 := at_inst1212 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [show reg v 20 = a.b.stream from h.stream];exact wr))
  have path : Path engine os.profile a.b (publishFinLog a.b) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+1204,4,[(.read,reg s 20+48,8)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+1212,4,[(.write,reg s 20+48,8)]⟩] v t at r2
    rw [h.stream] at r0 r2
    exact r0.append (r1.append r2)
  have store : t.mem = s.mem.write64 (a.b.stream+48) ((markFin q).flags.toBitVec) := by
    change s.mem.write64 (reg s 20+48) (s.mem.read64 (reg s 20+48) ||| 32) = _
    rw [h.stream,value];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,flagStore a.b (markFin q).flags m,
    bank.writeState g g.flagRange.1 mem,data.setFlags g (markFin q).flags⟩

end Quic.StreamOut.ARM64
