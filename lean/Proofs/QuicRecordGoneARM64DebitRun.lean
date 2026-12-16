import Proofs.QuicRecordGoneDebit
import Proofs.QuicRecordAtARM64
import Proofs.QuicRecordGoneARM64Flags
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def due (a : Invocation os) := flightBytes (arena a a.initial) (req a)
def sent (a : Invocation os) := packetBytes (arena a a.initial) (req a)
def remaining (a : Invocation os) := subtract (due a) (sent a)

theorem flightField (a : Invocation os) :
    Field (buffers a) (connection a + 2224) (flightOffset (req a)) :=
  a.input.connField 2224 (by decide) (by decide)

theorem debit_read (e : Loaded l a)
    (h : View (buffers a) (arena a s) (cleared (arena a a.initial) (req a))) :
    s.mem.read64 (connection a + 2224) = due a :=
  (prior_word h e (flightField a)).trans (prior_flight a.input.valid)

def debitTrace (p : Buffers) (c : Address) : List Event :=
  [⟨p.entry+68,4,[]⟩,⟨p.entry+72,4,[(.read,c+2224,8)]⟩,
    ⟨p.entry+76,4,[]⟩,⟨p.entry+80,4,[]⟩,⟨p.entry+84,4,[(.write,c+2224,8)]⟩]

theorem select_diff (s : State) (i : BitVec 5) (x y : Address)
    (old : reg s i = x-y) (flags : s.pstate = RecordAt.ARM64.compareFlags x y) :
    (program 0).evalInst (.condSelect .W64 .CSEL (.gpr i) .xzr (.gpr i) .CC) s =
      (s.writeReg64 (.gpr i) (subtract x y)).advancePC := by
  have op : (program 0).evalInst (.condSelect .W64 .CSEL (.gpr i) .xzr (.gpr i) .CC) s =
      (s.writeReg64 (.gpr i) (if !s.pstate.c then 0 else reg s i)).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,ConditionHolds,reg,
      State.readReg64]
  rw [op,old,flags,RecordAt.ARM64.compareCarry,subtract]
  by_cases cmp : y ≤ x
  · rw [decide_eq_true (BitVec.le_def.mp cmp),if_pos cmp];rfl
  · have lt : ¬ y.toNat ≤ x.toNat := fun le => cmp (BitVec.le_def.mpr le)
    rw [decide_eq_false lt,if_neg cmp];rfl

theorem debit_run (e : Loaded l a)
    (h : Ledger a s 68 (cleared (arena a a.initial) (req a))) :
    ∃ t, Steps (buffers a).entry (debitTrace (buffers a) (connection a)) s t ∧
      Ledger a t 88 (debited (arena a a.initial) (req a)) := by
  let p := buffers a
  let u := scalar s 17
  let v := scalar u 18
  let w := ((v.writeReg64 (.gpr 10) (due a - sent a)).setPState
    (RecordAt.ARM64.compareFlags (due a) (sent a))).advancePC
  let y := (w.writeReg64 (.gpr 10) (remaining a)).advancePC
  let t := scalar y 21
  have f := flightField a
  have image := h.image e
  have cu : reg u 19 = connection a := h.connPtr
  have cy : reg y 19 = connection a := h.connPtr
  have read : Grant u 18 := by
    change s.mem.canRead (reg u 19 + 2224) 8 = true
    rw [cu]
    exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have write : Grant y 21 := by
    change s.mem.canWrite (reg y 19 + 2224) 8 = true
    rw [cy,h.writes.writeable]
    exact e.writable _ _ (.inl (f.area e.geometry))
  have x : reg v 10 = due a := by
    change s.mem.read64 (reg u 19 + 2224) = _
    rw [cu];exact debit_read e h.view
  have z : reg v 9 = sent a := by
    change reg s 22 &&& 65535 = _
    rw [h.detail];rfl
  have sub : scalar v 19 = w := by
    refine (RecordAt.ARM64.subExec 0 v 10 10 9).trans ?_
    change ((v.writeReg64 (.gpr 10) (reg v 10 - reg v 9)).setPState
      (RecordAt.ARM64.compareFlags (reg v 10) (reg v 9))).advancePC = _
    rw [x,z]
  have sel : scalar w 20 = y := select_diff w 10 (due a) (sent a) rfl rfl
  have pcu : u.pc = p.entry + 72 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 76 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pcw : w.pc = p.entry + 80 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have pcy : y.pc = p.entry + 84 := by
    change w.pc + 4 = _
    rw [pcw,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 88 := by
    change y.pc + 4 = _
    rw [pcy,BitVec.add_assoc];rfl
  have path : Steps p.entry (debitTrace p (connection a)) s t := by
    have last := scalarStep (s := y) ⟨21,by decide⟩ image h.running pcy write (.stop t)
    rw [← sel] at last
    have pick := scalarStep (s := w) ⟨20,by decide⟩ image h.running pcw trivial last
    rw [← sub] at pick
    have all := scalarStep (s := s) ⟨17,by decide⟩ image h.running h.pc trivial
      (scalarStep (s := u) ⟨18,by decide⟩ image h.running pcu read
        (scalarStep (s := v) ⟨19,by decide⟩ image h.running pcv trivial pick))
    simpa only [debitTrace,observe,sub,sel,cu,cy] using all
  have mem : t.mem = s.mem.write64 (connection a + 2224) (remaining a) := by
    change s.mem.write64 (reg y 19 + 2224) (remaining a) = _
    rw [cy]
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := by intro hj; subst j; contradiction
    have n10 : j ≠ 10#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((((s.regs.write 9 (reg s 22 &&& 65535)).write 10 (s.mem.read64 (reg u 19 + 2224))).write 10 (due a - sent a)).write 10 (remaining a)).read j = _
    simp [RegFile.read,RegFile.write,n9,n10]
  have done := h.toControl.store e h.view f _ mem h.running h.sp fixed
  exact ⟨t,path,done.1,pct,h.base,h.recPtr,h.connPtr,h.ack,h.detail,done.2⟩

end Quic.RecordGone.ARM64