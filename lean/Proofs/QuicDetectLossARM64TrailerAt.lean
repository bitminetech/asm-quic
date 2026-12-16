import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RingWords
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

structure TrailerAt (a : Invocation os) (s : State) : Prop extends Initialized a s 204 where
  trailer : reg s 9 = trailerPtr (buffers a) a.input.ring

def trailerAtTrace (p : Buffers) : List Event := [⟨p.entry+196,4,[]⟩,⟨p.entry+200,4,[]⟩]

theorem trailerAt_run (e : Loaded l a) (h : RingWords a s) :
    ∃ t, Steps (buffers a).entry (trailerAtTrace (buffers a)) s t ∧ TrailerAt a t := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 9 (reg s 10 + (reg s 9 <<< 7)),pc := s.pc+4}
  let t : State := {u with regs := u.regs.write 9 (reg u 27+reg u 9),pc := u.pc+4}
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 200 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 204 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have step : scalar s 49 = u := by
    change (program 0).evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 10) (.gpr 9) .LSL 7) s = _
    simp [u,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,reg,HeapFree.ARM64.reg,
      State.readReg,State.writeReg,noCarryAdd,State.writeReg64,State.advancePC,State.setPC,State.setPState]
  have path : Steps p.entry (trailerAtTrace p) s t := by
    apply scalarStep (s := s) ⟨49,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 50 (scalar s 49)] (scalar s 49) _
    rw [step]
    exact scalarStep (s := u) ⟨50,by decide⟩ image h.running pcu trivial (.stop t)
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 9 _).write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9]

  refine ⟨t,path,⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,h.seeds⟩,?_⟩
  change reg s 27 + (reg s 10 + (reg s 9 <<< 7)) = _
  rw [h.base,h.ringBase,h.capacity,trailer_offset];rfl

end Quic.DetectLoss.Machine.ARM64
