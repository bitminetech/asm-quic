import Proofs.QuicDetectLossFirstSample
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64PacketBits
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

open Quic.RangesRemove.ARM64 (compareFlags compareCarry)
open Quic.StreamAdvance.ARM64 (zeroFlag)

def sampleCheckTrace (p : Buffers) (c : Address) : List Event :=
  [⟨p.entry+392,4,[(.read,c+2288,8)]⟩,⟨p.entry+396,4,[]⟩,⟨p.entry+400,4,[]⟩]

theorem sampleCheck_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt)
    (h : Tracking a s i item 392 q) (time : reg s 11 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (sampleCheckTrace (buffers a) (connection a)) s t ∧
      Tracking a t i item (if a.input.x.firstRTT.any (· < pkt.timeSent) = false then 508 else 404) q ∧
      reg t 11 = packetTimeW a.input item := by
  let p := buffers a
  have f : Field p (connection a+2288) (a.input.c+2288) :=
    a.input.connField 2288 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have value := Progress.firstSampleWord (a := a.input) h.progress valid
  have early := a.input.afterFirstSample valid h.atSlot live
  let u := scalar s 98
  let v := (u.setPState (compareFlags (reg u 11) (reg u 9))).advancePC
  have image := h.toControl.image e
  have rd : Grant s 98 := by
    change s.mem.canRead (reg s 19+2288) 8 = true
    rw [h.connPtr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have first : reg u 9 = firstW a.input := by
    change s.mem.read64 (reg s 19+2288) = _
    rw [h.connPtr];exact (prior_word same e f).trans value
  have cmp : scalar u 99 = v := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 9) .LSL 0) u = _
    simp [v,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have pcu : u.pc = p.entry + 396 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 400 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path : Steps p.entry (sampleCheckTrace p (connection a)) s (scalar v 100) := by
    have tail : Steps p.entry [observe p.entry 99 u,observe p.entry 100 v] u (scalar v 100) := by
      apply scalarStep (s := u) ⟨99,by decide⟩ image h.running pcu trivial
      change Steps p.entry [observe p.entry 100 (scalar u 99)] (scalar u 99) _
      rw [cmp]
      exact scalarStep (s := v) ⟨100,by decide⟩ image h.running pcv trivial (.stop _)
    have run := scalarStep (s := s) ⟨98,by decide⟩ image h.running h.pc rd tail
    simpa only [sampleCheckTrace,observe,h.connPtr] using run
  have branch : scalar v 100 =
      if a.input.x.firstRTT.any (· < pkt.timeSent) = false then v.setPC (v.pc+108) else v.advancePC := by
    change (if ConditionHolds .LS v.pstate then v.setPC (v.pc+108) else v.advancePC) = _
    have flag : ConditionHolds .LS v.pstate = true ↔
        (packetTimeW a.input item).toNat ≤ (firstW a.input).toNat := by
      have flags : v.pstate = compareFlags (reg u 11) (reg u 9) := rfl
      rw [flags,first,show reg u 11 = packetTimeW a.input item from time]
      simp only [ConditionHolds,compareCarry,zeroFlag]
      simp;omega
    simp only [flag,early]
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9]

  have hu : Tracking a u i item 396 q := ⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pcu,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩
  rw [branch] at path
  by_cases before : a.input.x.firstRTT.any (· < pkt.timeSent) = false
  · rw [if_pos before] at path ⊢
    have eq : v.setPC (v.pc+108) =
        {u with pstate := v.pstate,pc := p.entry+508} := by
      unfold State.setPC
      rw [pcv,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,hu.flags v.pstate _,time⟩
  · rw [if_neg before] at path ⊢
    have eq : v.advancePC =
        {u with pstate := v.pstate,pc := p.entry+404} := by
      unfold State.advancePC
      rw [pcv,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,hu.flags v.pstate _,time⟩

end Quic.DetectLoss.Machine.ARM64
