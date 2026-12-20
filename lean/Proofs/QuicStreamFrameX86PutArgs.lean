import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86Cap

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

def idArgsLog (b : Buffers) : List Event :=
  [⟨b.entry+124,4,[]⟩,
   ⟨b.entry+128,3,[]⟩,
   ⟨b.entry+131,5,[]⟩]

theorem idArgsScope (e : Loaded l a) : Scoped os.profile a.b (idArgsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 131)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem idArgs (e : Loaded l a) {fit : representable a.b.q} (h : Active a s 124)
    (ready : Staged a fit .streamID s) :
    ∃ t, Path engine os.profile a.b (idArgsLog a.b) s t ∧
      BeforePut a fit .streamID t := by
  let u := inst124 s
  let v := inst128 u
  let t := inst131 v
  have r0 := at_inst124 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+128 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst128 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+131 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst131 (s := v) e h.frame h.live p2
  have p3 : t.rip = a.b.entry+136 := by
    change v.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (idArgsLog a.b) s t := by
    have p0 : s.rip = a.b.entry+124 := h.pc
    simpa [idArgsLog,observe,p0,p1,p2] using r0.append (r1.append r2)
  refine ⟨t,path,⟨h.frame,p3,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,
    h.report,h.live,h.direction,h.ambient⟩,⟨ready.bank,ready.prior⟩,?_,?_,?_⟩
  · change s.regs.rbp+32 = a.b.stream+32
    rw [h.stream]
  · change s.regs.rsp = Field.cap os.profile a.b
    rw [h.sp,Field.cap,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl];simp
  · change s.regs.rsp+8 = _
    rw [h.sp];exact localCell 8

def offsetArgsLog (b : Buffers) : List Event :=
  [⟨b.entry+149,3,[]⟩,
   ⟨b.entry+152,3,[]⟩,
   ⟨b.entry+155,5,[]⟩]

theorem offsetArgsScope (e : Loaded l a) : Scoped os.profile a.b (offsetArgsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 149)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 152)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 155)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offsetArgs (e : Loaded l a) {fit : representable a.b.q} (h : Active a s 149)
    (ready : Staged a fit .streamOffset s) :
    ∃ t, Path engine os.profile a.b (offsetArgsLog a.b) s t ∧
      BeforePut a fit .streamOffset t := by
  let u := inst149 s
  let v := inst152 u
  let t := inst155 v
  have r0 := at_inst149 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+152 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst152 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+155 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst155 (s := v) e h.frame h.live p2
  have p3 : t.rip = a.b.entry+160 := by
    change v.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (offsetArgsLog a.b) s t := by
    have p0 : s.rip = a.b.entry+149 := h.pc
    simpa [offsetArgsLog,observe,p0,p1,p2] using r0.append (r1.append r2)
  refine ⟨t,path,⟨h.frame,p3,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,
    h.report,h.live,h.direction,h.ambient⟩,⟨ready.bank,ready.prior⟩,?_,?_,?_⟩
  · exact h.request
  · change s.regs.rsp = Field.cap os.profile a.b
    rw [h.sp,Field.cap,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl];simp
  · change s.regs.rsp+24 = _
    rw [h.sp];exact localCell 24

end Quic.StreamFrame.X86_64
