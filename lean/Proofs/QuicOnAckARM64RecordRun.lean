import Expected.QuicOnAckARM64SpaceCall
import Expected.QuicOnAckARM64RecordCall
import Proofs.QuicOnAckARM64RecordEntry
import Proofs.QuicRecordAtARM64Baseline

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {k : Pass} {i : Address} {t : Arm64.State}
open Quic.Baseline (Equal)

open Quic.RecordAt.ARM64 (CountedSteps)

private theorem record_step_unique {base : BitVec 64} {s a b : Arm64.State}
    (first : Arm64.Step (RecordAt.ARM64.program base) s a) (second : Arm64.Step (RecordAt.ARM64.program base) s b) : a = b := by
  have unhooked : (RecordAt.ARM64.program base).externAt? s.pc = none := rfl
  cases first <;> cases second <;> simp_all

private theorem record_counted_unique {base : BitVec 64} {n : Nat} {s a b : Arm64.State}
    (first : CountedSteps (RecordAt.ARM64.program base) n s a) (second : CountedSteps (RecordAt.ARM64.program base) n s b) : a = b := by
  induction first generalizing b with
  | zero => cases second; rfl
  | next one _ ih =>
    cases second with
    | next other rest =>
      cases record_step_unique one other
      exact ih rest

theorem recordRaw_unique {u : Arm64.State} (left : recordRaw a.b s t) (right : recordRaw a.b s u) : t = u := by
  exact record_counted_unique left right

theorem record_equal (os : OS) : Equal (RecordAt.ARM64.registered (recordOS os)).Requirements := by
  cases os with
  | linux => exact RecordAt.ARM64.linux_equal
  | windows => exact RecordAt.ARM64.windows_equal
  | macos => exact RecordAt.ARM64.macos_equal


def recordKey (p : Profile) (b : Buffers) (k : Pass) : RecordAt.Registered.Public :=
  ⟨b.child .recordAt,b.connection,recordIn p b,recordOut p b,childSP p b,resume b k.call⟩

def recordTrace (p : Profile) (b : Buffers) (k : Pass) :=
  RecordAt.Registered.trace p (recordKey p b k)

structure RecordEvidence (a : Invocation os) (k : Pass) (value : Address) (s t : Arm64.State) : Prop where
  pc : t.pc = resume a.b k.call
  sp : t.sp = s.sp
  live : t.status = .Running
  keeps : ∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 →
    t.regs.read i = s.regs.read i
  ambient : RecordAt.ARM64.ambient t = RecordAt.ARM64.ambient s
  mem : t.mem = s.mem.write64 (recordOut os.profile a.b) value

theorem AtRecord.run (h : AtRecord a m slots k i s) (e : Loaded l a) (z : RecordImage a)
    (scan : Scannable a.b m i) (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a rest))
      [.nested .recordAt (.inr (.inl (recordTrace os.profile a.b k)))] s t ∧ RecordEvidence a k (recordInput a.b m i).word s t := by
  let d := recordLoad (a.calls (k.call.index os.profile))
  let machine := RecordAt.ARM64.registered (recordOS os)
  have entry := h.entry e z scan
  have proof := record_equal os
  obtain ⟨t,run⟩ := proof.terminationAndBounds.1 d s entry
  let es := RecordAt.Registered.trace (recordOS os).profile (machine.publicKey d s)
  have abi := proof.callingConvention.2 d s es t entry run
  have mem := (proof.referenceOutput d s es t entry run).1
  have fp := proof.memoryBounds d s es t entry run
  have ret : d.actualCall + 4 = resume a.b k.call :=
    (record_link _).trans (resume_eq e k.call).symm
  have dest : d.actualEntry = a.b.child .recordAt := (record_entry _).trans (recordTarget k e)
  have publicKey : machine.publicKey d s = recordKey os.profile a.b k := by
    change RecordAt.Registered.Public.mk d.actualEntry (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) (s.readReg64 (.gpr 2)) s.sp
      (d.actualCall + 4) = _
    rw [dest,h.sp,ret,h.conn,h.arg,h.out]
    rfl
  have log : es = recordTrace os.profile a.b k := by
    unfold es recordTrace
    rw [publicKey,show (recordOS os).profile = os.profile by cases os <;> rfl]
  have raw : recordRaw a.b s t := by
    rw [recordRaw,← dest]
    exact run.1
  have evidence : RecordEvidence a k (recordInput a.b m i).word s t := by
    refine ⟨abi.1.trans ret,abi.2.1,abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩
    change t.mem = s.mem.write64 (s.readReg64 (.gpr 2)) (RecordAt.ARM64.inputWords s).word at mem
    rw [h.out,h.input e] at mem
    exact mem
  refine ⟨t,?_,evidence⟩
  rw [← log]
  have site : (callSite (k.call.index os.profile)).kind = .recordAt := by
    cases k <;> cases os <;> rfl
  refine Route.call .recordAt (Call.lookup.present os.profile) (congrArg some h.pcEq) raw ?_
    (fun _ right => recordRaw_unique (a := a) raw right)
  exact ⟨_,site,entry,run,fp⟩

end Quic.OnAck.ARM64
