import Proofs.QuicStateSizeARM64Memory

namespace Quic.StateSize.ARM64

open Arm64 hiding TraceEvent
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Load Profile Event)
open Quic.Layout.ARM64 (OS configPtr extentPtr outputPtr byteAt)
open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_readOutside write64_canRead)
open Quic.ShellInit.ARM64 (saveBase saved slot saveWords savePre save readPair readLast alignedMask saveAligned atSite)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
private theorem advance (base : Address) (i : Nat) : atSite base i + 4#64 = atSite base (i+1) := by
  unfold atSite
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]


private theorem advanceAt (s : State) (base : Address) (i : Nat) (h : s.pc = atSite base i) :
    s.advancePC = s.setPC (atSite base (i+1)) := by
  unfold State.advancePC
  rw [h,advance]; rfl

theorem stored {os base s} (e : Start os base s) (k : Nat) (h : k ≤ 12) :
    Storage s (saveWords s k) k := by
  induction k with
  | zero => exact initialStorage _
  | succ k ih => exact Storage.push e (ih (by omega)) h

def enter (base : Address) (s : State) (i : Nat) : State :=
  let k := if i = 1 then 2 else 2 * (i-1)
  let u := ((s.setMem (saveWords s k)).writeReg64 .sp (saveBase s)).setPC (atSite base i)
  if i = 1 then u else u.writeReg64 (.gpr 29) (saveBase s)

def preTrace (base : Address) (s : State) : List TraceEvent :=
  let push (i j : Nat) : TraceEvent := (atSite base i, none, some (saveBase s + BitVec.ofNat 64 j,16))
  [push 0 0, (atSite base 1,none,none), push 2 16, push 3 32, push 4 48, push 5 64, push 6 80]

theorem prologue {os base s} (e : Start os base s) :
    Fetched (program os base) s (preTrace base s) (enter base s 7) := by
  have initial : s.spAligned = true := by simp [State.spAligned, alignedMask _ e.stack]
  have aligned : saveBase s &&& 15#64 = 0#64 := alignedMask _ (saveAligned _ e.stack)
  have neg : s.sp + (-96 : Address) = saveBase s := by rw [← BitVec.sub_eq_add_neg]; rfl
  have zero : s.pc = atSite base 0 := by simp [atSite,e.pc]
  have p0 : Fetched (program os base) s [(atSite base 0,none,some (saveBase s + BitVec.ofNat 64 0,16))]
      (enter base s 1) := by
    refine retired e (initialStorage s).safe e.running zero (by simp [words])
      (i := .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) (by cases os <;> decide +kernel) ?_ ?_
    · change (s.pc,none,some (s.sp + (-96 : Address),16)) = _
      rw [zero,neg,BitVec.add_zero]
    · rw [savePre _ _ _ _ _ initial (by rw [neg]; simpa [saveBase] using e.stackWrite 0 8 (by decide))
        (by rw [neg]; exact e.stackWrite 8 8 (by decide)),neg]
      rw [advanceAt ((s.setMem ((s.mem.write64 (saveBase s) (s.readReg64 (.gpr 29))).write64 (saveBase s + 8) (s.readReg64 .lr))).writeReg64 .sp (saveBase s)) base 0 zero]
      have eq : saveWords s 2 =
          (s.mem.write64 (saveBase s) (s.readReg64 (.gpr 29))).write64
            (saveBase s + 8) (s.readReg64 .lr) := by
        have base0 : slot s 0 = saveBase s := BitVec.add_zero _
        rw [saveWords,saveWords,saveWords,base0]
        rfl
      rw [← eq]
      rfl
  have p1 : Fetched (program os base) (enter base s 1) [(atSite base 1,none,none)] (enter base s 2) := by
    refine retired (t := enter base s 1) (stepIndex := 1) e (stored e 2 (by decide)).safe e.running rfl
      (by simp [words]) (i := .addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by cases os <;> decide +kernel) rfl ?_
    let t := enter base s 1
    change (t.writeReg64 (.gpr 29) (AddWithCarry64 t.sp 0 false).1).advancePC = _
    have plus (v : Address) : (AddWithCarry64 v 0 false).1 = v := by
      change (0#65 + (0#65 + v.setWidth 65)).setWidth 64 = _
      simp
    rw [plus,advanceAt _ base 1 rfl]
    rfl
  have p2 : Fetched (program os base) (enter base s 2)
      [(atSite base 2,none,some (saveBase s + BitVec.ofNat 64 16,16))] (enter base s 3) := by
    have f := (stored e 2 (by decide)).safe
    let t := enter base s 2
    refine retired (t := t) (stepIndex := 2) e f e.running rfl (by simp [words])
      (i := .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16#64)) (by cases os <;> decide +kernel) rfl ?_
    have al : t.spAligned = true := by
      change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    have high : saveBase s + 16 + 8 = saveBase s + 24 := by rw [BitVec.add_assoc]; rfl
    rw [save _ _ _ _ _ al
      ((f.writeable _ _).trans (e.stackWrite 16 8 (by decide))) (by
        change (saveWords s 2).canWrite (saveBase s + 16 + 8) 8 = true
        rw [high, f.writeable]; exact e.stackWrite 24 8 (by decide)),advanceAt _ base 2 rfl]
    change (t.setMem (((saveWords s 2).write64 (saveBase s + 16) (saved s 2)).write64
      (saveBase s + 16 + 8) (saved s 3))).setPC (atSite base 3) = _
    rw [high]
    rfl
  have p3 : Fetched (program os base) (enter base s 3)
      [(atSite base 3,none,some (saveBase s + BitVec.ofNat 64 32,16))] (enter base s 4) := by
    have f := (stored e 4 (by decide)).safe
    let t := enter base s 3
    refine retired (t := t) (stepIndex := 3) e f e.running rfl (by simp [words])
      (i := .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32#64)) (by cases os <;> decide +kernel) rfl ?_
    have al : t.spAligned = true := by
      change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    have high : saveBase s + 32 + 8 = saveBase s + 40 := by rw [BitVec.add_assoc]; rfl
    rw [save _ _ _ _ _ al
      ((f.writeable _ _).trans (e.stackWrite 32 8 (by decide))) (by
        change (saveWords s 4).canWrite (saveBase s + 32 + 8) 8 = true
        rw [high, f.writeable]; exact e.stackWrite 40 8 (by decide)),advanceAt _ base 3 rfl]
    change (t.setMem (((saveWords s 4).write64 (saveBase s + 32) (saved s 4)).write64
      (saveBase s + 32 + 8) (saved s 5))).setPC (atSite base 4) = _
    rw [high]
    rfl
  have p4 : Fetched (program os base) (enter base s 4)
      [(atSite base 4,none,some (saveBase s + BitVec.ofNat 64 48,16))] (enter base s 5) := by
    have f := (stored e 6 (by decide)).safe
    let t := enter base s 4
    refine retired (t := t) (stepIndex := 4) e f e.running rfl (by simp [words])
      (i := .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48#64)) (by cases os <;> decide +kernel) rfl ?_
    have al : t.spAligned = true := by
      change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    have high : saveBase s + 48 + 8 = saveBase s + 56 := by rw [BitVec.add_assoc]; rfl
    rw [save _ _ _ _ _ al
      ((f.writeable _ _).trans (e.stackWrite 48 8 (by decide))) (by
        change (saveWords s 6).canWrite (saveBase s + 48 + 8) 8 = true
        rw [high, f.writeable]; exact e.stackWrite 56 8 (by decide)),advanceAt _ base 4 rfl]
    change (t.setMem (((saveWords s 6).write64 (saveBase s + 48) (saved s 6)).write64
      (saveBase s + 48 + 8) (saved s 7))).setPC (atSite base 5) = _
    rw [high]
    rfl
  have p5 : Fetched (program os base) (enter base s 5)
      [(atSite base 5,none,some (saveBase s + BitVec.ofNat 64 64,16))] (enter base s 6) := by
    have f := (stored e 8 (by decide)).safe
    let t := enter base s 5
    refine retired (t := t) (stepIndex := 5) e f e.running rfl (by simp [words])
      (i := .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64#64)) (by cases os <;> decide +kernel) rfl ?_
    have al : t.spAligned = true := by
      change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    have high : saveBase s + 64 + 8 = saveBase s + 72 := by rw [BitVec.add_assoc]; rfl
    rw [save _ _ _ _ _ al
      ((f.writeable _ _).trans (e.stackWrite 64 8 (by decide))) (by
        change (saveWords s 8).canWrite (saveBase s + 64 + 8) 8 = true
        rw [high, f.writeable]; exact e.stackWrite 72 8 (by decide)),advanceAt _ base 5 rfl]
    change (t.setMem (((saveWords s 8).write64 (saveBase s + 64) (saved s 8)).write64
      (saveBase s + 64 + 8) (saved s 9))).setPC (atSite base 6) = _
    rw [high]
    rfl
  have p6 : Fetched (program os base) (enter base s 6)
      [(atSite base 6,none,some (saveBase s + BitVec.ofNat 64 80,16))] (enter base s 7) := by
    have f := (stored e 10 (by decide)).safe
    let t := enter base s 6
    refine retired (t := t) (stepIndex := 6) e f e.running rfl (by simp [words])
      (i := .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80#64)) (by cases os <;> decide +kernel) rfl ?_
    have al : t.spAligned = true := by
      change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    have high : saveBase s + 80 + 8 = saveBase s + 88 := by rw [BitVec.add_assoc]; rfl
    rw [save _ _ _ _ _ al
      ((f.writeable _ _).trans (e.stackWrite 80 8 (by decide))) (by
        change (saveWords s 10).canWrite (saveBase s + 80 + 8) 8 = true
        rw [high, f.writeable]; exact e.stackWrite 88 8 (by decide)),advanceAt _ base 6 rfl]
    change (t.setMem (((saveWords s 10).write64 (saveBase s + 80) (saved s 10)).write64
      (saveBase s + 80 + 8) (saved s 11))).setPC (atSite base 7) = _
    rw [high]
    rfl
  exact p0.append (p1.append (p2.append (p3.append (p4.append (p5.append (p6))))))



end Quic.StateSize.ARM64
