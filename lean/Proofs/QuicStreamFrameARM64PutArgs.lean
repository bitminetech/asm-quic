import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Cap

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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

def idArgsLog (b : Buffers) : List Event :=
  [⟨b.entry+140,4,[]⟩,
   ⟨b.entry+144,4,[]⟩,
   ⟨b.entry+148,4,[]⟩]

theorem idArgsScope (e : Loaded l a) : Scoped os.profile a.b (idArgsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem idArgs (e : Loaded l a) {fit : representable a.b.q} (h : Active a s 140)
    (ready : Staged a fit .streamID s) :
    ∃ t, Path engine os.profile a.b (idArgsLog a.b) s t ∧
      BeforePut a fit .streamID t := by
  let u := inst140 s
  let v := inst144 u
  let t := inst148 v
  have r0 := at_inst140 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+144 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst144 (s := u) e h.frame h.live p1
  have p2 : v.pc = a.b.entry+148 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst148 (s := v) e h.frame h.live p2
  have p3 : t.pc = a.b.entry+152 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (idArgsLog a.b) s t := by
    exact r0.append (r1.append r2)
  refine ⟨t,path,⟨h.frame,p3,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,
    h.report,h.live,h.vectors,h.platform⟩,⟨ready.bank,ready.prior⟩,?_,?_,?_⟩
  · change reg s 20+32 = a.b.stream+32
    rw [h.stream]
  · change s.sp = Field.cap os.profile a.b
    rw [h.sp,Field.cap,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl];simp
  · change s.sp+8 = _
    rw [h.sp];exact localCell 8

def offsetArgsLog (b : Buffers) : List Event :=
  [⟨b.entry+160,4,[]⟩,
   ⟨b.entry+164,4,[]⟩,
   ⟨b.entry+168,4,[]⟩]

theorem offsetArgsScope (e : Loaded l a) : Scoped os.profile a.b (offsetArgsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 164)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offsetArgs (e : Loaded l a) {fit : representable a.b.q} (h : Active a s 160)
    (ready : Staged a fit .streamOffset s) :
    ∃ t, Path engine os.profile a.b (offsetArgsLog a.b) s t ∧
      BeforePut a fit .streamOffset t := by
  let u := inst160 s
  let v := inst164 u
  let t := inst168 v
  have r0 := at_inst160 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+164 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst164 (s := u) e h.frame h.live p1
  have p2 : v.pc = a.b.entry+168 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst168 (s := v) e h.frame h.live p2
  have p3 : t.pc = a.b.entry+172 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (offsetArgsLog a.b) s t := by
    exact r0.append (r1.append r2)
  refine ⟨t,path,⟨h.frame,p3,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,
    h.report,h.live,h.vectors,h.platform⟩,⟨ready.bank,ready.prior⟩,?_,?_,?_⟩
  · exact h.request
  · change s.sp = Field.cap os.profile a.b
    rw [h.sp,Field.cap,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl];simp
  · change s.sp+24 = _
    rw [h.sp];exact localCell 24

end Quic.StreamFrame.ARM64
