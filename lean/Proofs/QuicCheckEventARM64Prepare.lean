import Proofs.QuicVgetARM64
import Proofs.QuicCheckEventARM64State

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


set_option linter.unusedSimpArgs false

theorem wordLoad (base : Address) (s : State) (d b : BitVec 5) (off : Address)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem wordStore (base : Address) (s : State) (d b : BitVec 5) (off : Address)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]


def set (s : State) (r : BitVec 5) (v : Address) := (s.writeReg64 (.gpr r) v).advancePC


theorem Live.setReg (h : Live c s) {r : BitVec 5} (lo : 3 ≤ r.toNat) (hi : r.toNat < 18) (v : Address) :
    Live c (set s r v) := by
  have nz (i : BitVec 5) (a : i.toNat < 3 ∨ 18 ≤ i.toNat) : i ≠ r := by
    intro eq;subst i;omega
  have keep (i : BitVec 5) (a : i.toNat < 3 ∨ 18 ≤ i.toNat) :
      (set s r v).regs.read i = s.regs.read i := by
    have nr : r ≠ 31#5 := by intro e;rw [e] at hi;contradiction
    simp [nr,set,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,nz i a,(nz i a).symm]
  exact ⟨h.kept,h.running,h.sp,h.vec,fun i u v => (keep i (.inr u)).trans (h.saved i u v),
    h.fp,h.lr,(keep 0 (by decide)).trans h.event,(keep 1 (by decide)).trans h.room,
    (keep 2 (by decide)).trans h.output⟩

open Quic.Vget.ARM64 (compareFlags compareCarry)
def tested (s : State) (x y : Address) := (s.setPState (compareFlags x y)).advancePC
def checked (s : State) (x y pc : Address) := (tested s x y).setPC pc

theorem Live.checkedAt (h : Live c s) (x y pc : Address) : Live c (checked s x y pc) :=
  ⟨h.kept,h.running,h.sp,h.vec,h.saved,h.fp,h.lr,h.event,h.room,h.output⟩

theorem compare (base : Address) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      tested s (reg s a) (reg s b) := by
  simp [tested,reg,Program.evalInst, execInstWithSvc, shift64, evalAddSub, State.writeReg, State.writeReg64,
    RegFile.write, compareFlags, shiftVal, State.readReg]

theorem subCarry (x y : Address) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

theorem zeroFlag (a b : Address) :
    (compareFlags a b).z = decide (a.toNat = b.toNat) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [subCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have h' : a - b + b = b := by rw [h, BitVec.zero_add]
    rw [BitVec.sub_add_cancel] at h'
    rw [h']
  · intro h
    rw [BitVec.eq_of_toNat_eq h, BitVec.sub_self]

theorem roomValue (h : Live c s) : s.mem.read64 c.d.a.room = num c.d.a.count := by
  exact (h.kept.read64 _ (fun j hj => inputKept c.d (r := c.d.a.header)
    (by simp) _ (member c.d.room (i := j) hj))).trans c.loaded.room

theorem fieldValue (h : Live c s) {i : Nat} (fits : i+8 ≤ c.d.a.count) :
    s.mem.read64 (atByte c.d.a.event i) = field c i := by
  unfold field fields bounded
  rw [if_pos (show i + 8 ≤ (args (model os) c).count from fits)]
  exact h.kept.read64 _ (fun j hj => fieldCell c.d fits hj)

end Quic.CheckEvent.ARM64
