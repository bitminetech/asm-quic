import Proofs.QuicStreamAdvanceARM64Cmp
import Proofs.QuicDetectLossARM64Locate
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


structure Selected (a : Invocation os) (s : State) (off : Nat) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  base : reg s 27 = (buffers a).state
  index : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  view : View (buffers a) (arena a s) (arena a a.initial)

open Quic.RangesRemove.ARM64 (compareFlags)
open Quic.StreamAdvance.ARM64 (hi_flag)

def gateTrace (p : Buffers) : List Event := [⟨p.entry+44,4,[]⟩,⟨p.entry+48,4,[]⟩]

theorem gate (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (gateTrace (buffers a)) s t ∧
      Selected a t (if 2 < a.input.x.space then 592 else 52) := by
  let p := buffers a
  let u := (s.setPState (compareFlags (space a) 2)).advancePC
  have cmp : scalar s 11 = u := by
    change (program 0).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 20) 2 false) s = _
    unfold u
    rw [← h.index]
    simp [u,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      execAddSubImm,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have pc : u.pc = p.entry + 48 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have test : scalar u 12 = if 2 < a.input.x.space then u.setPC (u.pc+544)
      else u.advancePC := by
    change (program 0).evalInst (.bCond .HI 544) u = _
    have flags : u.pstate = compareFlags (space a) 2 := rfl
    have eq : (space a).toNat = a.input.x.space := a.input.space_nat
    simp [Program.evalInst,execInstWithSvc,flags,hi_flag,eq]
  have path : Steps p.entry (gateTrace p) s (scalar u 12) := by
    apply scalarStep (s := s) ⟨11,by decide⟩ (h.toControl.image e) h.running h.pc trivial
    change Steps p.entry [observe p.entry 12 (scalar s 11)] (scalar s 11) _
    rw [cmp]
    exact scalarStep (s := u) ⟨12,by decide⟩ (h.toControl.image e) h.running pc trivial (.stop _)
  rw [test] at path
  by_cases hi : 2 < a.input.x.space
  · rw [if_pos hi] at path
    rw [if_pos hi]
    exact ⟨_,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
      by change u.pc + 544 = _; rw [pc,BitVec.add_assoc];rfl,h.base,h.index,h.connPtr,h.view⟩
  · rw [if_neg hi] at path
    rw [if_neg hi]
    exact ⟨_,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
      by change u.pc + 4 = _; rw [pc,BitVec.add_assoc];rfl,h.base,h.index,h.connPtr,h.view⟩

end Quic.DetectLoss.Machine.ARM64
