import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Reload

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

variable {n : Nat}

def chargeStreamLog (b : Buffers) : List Event :=
  [⟨b.entry+1168,4,[(.read,b.stream+104,8)]⟩,
   ⟨b.entry+1172,4,[]⟩,
   ⟨b.entry+1176,4,[(.write,b.stream+104,8)]⟩]

theorem chargeStreamScope (e : Loaded l a) : Scoped os.profile a.b (chargeStreamLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+104) 8 := .inl (g.streamRead (i := 104) (by decide))
  have wr := sentWrite os.profile a.b
  refine Scoped.cons (g.observed (d := 1168)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+104,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 1172)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1176)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+104,8)) wr)) ?_
  exact .empty

theorem chargeStream (e : Loaded l a) (src : Billing a s 1168 q job n)
    (fit : q.sent+n < 2^64) :
    ∃ t, Path engine os.profile a.b (chargeStreamLog a.b) s t ∧
      Billing a t 1180 (addStream q n) job n := by
  have g := e.geometry
  have wr := sentWrite os.profile a.b
  have h := src.active
  obtain ⟨m,bank,data⟩ := src.snapshot
  have live := (src.view.words e).sent
  have sum := wordAdd live (wordNat (by omega : n < 2^64)) fit
  let u := inst1168 s
  let v := inst1172 u
  let t := inst1176 v
  have p0 : s.pc = a.b.entry+1168 := h.pc
  have p1 : u.pc = a.b.entry+1172 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+1176 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have pc : t.pc = a.b.entry+1180 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r0 := at_inst1168 e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl (g.streamRead (i := 104) (by decide))))
  have r1 := at_inst1172 (s := u) e h.frame h.live p1
  have r2 := at_inst1176 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [show reg v 20 = a.b.stream from h.stream];exact wr))
  have path : Path engine os.profile a.b (chargeStreamLog a.b) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+1168,4,[(.read,reg s 20+104,8)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+1176,4,[(.write,reg s 20+104,8)]⟩] v t at r2
    rw [h.stream] at r0 r2
    exact r0.append (r1.append r2)
  have store : t.mem = s.mem.write64 (a.b.stream+104)
      (s.mem.read64 (a.b.stream+104) + BitVec.ofNat 64 n) := by
    change s.mem.write64 (reg s 20+104) (s.mem.read64 (reg s 20+104) + reg s 0) = _
    rw [h.stream,src.actual]
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,
    ⟨_,bank.writeState g (g.streamRead (i := 104) (by decide)) mem,data.addStream g sum⟩,
    src.actual,src.flag,src.count⟩

def chargeConnectionLog (b : Buffers) : List Event :=
  [⟨b.entry+1180,4,[(.read,b.connection+2120,8)]⟩,
   ⟨b.entry+1184,4,[]⟩,
   ⟨b.entry+1188,4,[(.write,b.connection+2120,8)]⟩]

theorem chargeConnectionScope (e : Loaded l a) : Scoped os.profile a.b (chargeConnectionLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.connection+2120) 8 := .inl (g.connectionRead (i := 2120) (by decide))
  have wr := chargeWrite os.profile a.b
  refine Scoped.cons (g.observed (d := 1180)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2120,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 1184)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1188)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+2120,8)) wr)) ?_
  exact .empty

theorem chargeConnection (e : Loaded l a) (src : Billing a s 1180 q job n)
    (fit : q.connSent+n < 2^64) :
    ∃ t, Path engine os.profile a.b (chargeConnectionLog a.b) s t ∧
      Billing a t 1192 (addConnection q n) job n := by
  have g := e.geometry
  have wr := chargeWrite os.profile a.b
  have h := src.active
  obtain ⟨m,bank,data⟩ := src.snapshot
  have live := (src.view.words e).charged
  have sum := wordAdd live (wordNat (by omega : n < 2^64)) fit
  let u := inst1180 s
  let v := inst1184 u
  let t := inst1188 v
  have p0 : s.pc = a.b.entry+1180 := h.pc
  have p1 : u.pc = a.b.entry+1184 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+1188 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have pc : t.pc = a.b.entry+1192 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r0 := at_inst1180 e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (g.connectionRead (i := 2120) (by decide))))
  have r1 := at_inst1184 (s := u) e h.frame h.live p1
  have r2 := at_inst1188 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [show reg v 19 = a.b.connection from h.connection];exact wr))
  have path : Path engine os.profile a.b (chargeConnectionLog a.b) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+1180,4,[(.read,reg s 19+2120,8)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+1188,4,[(.write,reg s 19+2120,8)]⟩] v t at r2
    rw [h.connection] at r0 r2
    exact r0.append (r1.append r2)
  have store : t.mem = s.mem.write64 (a.b.connection+2120)
      (s.mem.read64 (a.b.connection+2120) + BitVec.ofNat 64 n) := by
    change s.mem.write64 (reg s 19+2120) (s.mem.read64 (reg s 19+2120) + reg s 0) = _
    rw [h.connection,src.actual]
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,
    ⟨_,bank.writeState g (g.connectionRead (i := 2120) (by decide)) mem,data.addConnection g sum⟩,
    src.actual,src.flag,src.count⟩

end Quic.StreamOut.ARM64
