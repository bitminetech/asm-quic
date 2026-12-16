import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RowCompare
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

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def rowAckTrace (p : Buffers) (b : Address) : List Event :=
  [⟨p.entry+428,4,[(.read,b+16,8)]⟩,⟨p.entry+432,4,[]⟩,⟨p.entry+436,4,[]⟩]

theorem rowAck_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (h : RowScan a s i item 428 q (row :: rows) bar) (stamp : reg s 13 = rowTime row) :
    ∃ t, Steps (buffers a).entry (rowAckTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows))) s t ∧
      RowScan a t i item 440 q (row :: rows) (if row.acknowledged then rowTime row else bar) := by
  let p := buffers a
  let b := rowPtr (buffers a) a.input.ring a.input.x (row :: rows)
  have f : Field p (b+16) (rowOffset a.input.ring a.input.x (row :: rows)+16) :=
    a.input.rowField valid h.atSlot h.tail 16 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).rowWord valid store h.atSlot h.tail 16 (by decide)
  have val := (prior_word (s := s) same e f).trans stable
  have flag := (a.input.historyData valid h.atSlot h.tail).2.2
  let u := scalar s 107
  let v : State := {u with pc := u.pc+4,pstate := (scalar u 108).pstate}
  let next := if row.acknowledged then rowTime row else bar
  let t : State := {v with regs := v.regs.write 12 next,pc := v.pc+4}
  have image := h.toControl.image e
  have grant : Grant s 107 := by
    change s.mem.canRead (reg s 9+16) 8 = true
    rw [h.addr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have word : reg u 14 = rowInfo a.input (row :: rows) := by
    change s.mem.read64 (reg s 9+16) = _
    rw [h.addr];exact val
  have z : v.pstate.z = (reg u 14 &&& 4 == 0) := by
    change ((program 0).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 14) 4) u).pstate.z = _
    simp [Program.evalInst,execInstWithSvc,evalLogical,State.readReg,State.writeReg,
      State.readReg64,State.setPState,State.setPC,State.advancePC,reg,HeapFree.ARM64.reg]
  have sel : scalar v 109 = t := by
    change (v.writeReg64 (.gpr 12) (if v.pstate.z then reg v 12 else reg v 13)).advancePC = _
    have cond : (!v.pstate.z) = row.acknowledged := by rw [z,word];exact flag
    have eq : (if v.pstate.z then reg v 12 else reg v 13) = next := by
      unfold next
      rw [show reg v 12 = bar from h.barrier,show reg v 13 = rowTime row from stamp,← cond]
      cases v.pstate.z <;> rfl
    rw [eq];rfl
  have pcu : u.pc = p.entry + 432 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 436 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 440 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have path : Steps p.entry (rowAckTrace p b) s t := by
    have last := scalarStep (s := v) ⟨109,by decide⟩ image h.running pcv trivial (.stop (scalar v 109))
    rw [sel] at last
    have run := scalarStep (s := s) ⟨107,by decide⟩ image h.running h.pc grant
      (scalarStep (s := u) ⟨108,by decide⟩ image h.running pcu trivial last)
    simpa only [rowAckTrace,observe,h.addr] using run
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n12 : j ≠ 12#5 := fun hj => (by decide : ¬18 ≤ (12#5).toNat) (hj ▸ hi)
    have n14 : j ≠ 14#5 := fun hj => (by decide : ¬18 ≤ (14#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 14 _).write 12 _).read j = _
    simp [RegFile.read,RegFile.write,n12,n14]

  exact ⟨t,path,⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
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
    h.record⟩,
    h.tail,
    h.time,
    h.addr,
    h.count,
    rfl⟩⟩

end Quic.DetectLoss.Machine.ARM64
