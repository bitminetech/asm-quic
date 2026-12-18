import Proofs.QuicRecordSentARM64Lookup

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


section
open Quic.RecordAt.ARM64 (CountedSteps)

private theorem step_unique {base : BitVec 64} {s a b : State}
    (first : Step (Quic.RecordAt.ARM64.program base) s a) (second : Step (Quic.RecordAt.ARM64.program base) s b) : a = b := by
  have unhooked : (Quic.RecordAt.ARM64.program base).externAt? s.pc = none := rfl
  cases first <;> cases second <;> simp_all

private theorem counted_unique {base : BitVec 64} {n : Nat} {s a b : State}
    (first : CountedSteps (Quic.RecordAt.ARM64.program base) n s a) (second : CountedSteps (Quic.RecordAt.ARM64.program base) n s b) : a = b := by
  induction first generalizing b with
  | zero => cases second; rfl
  | next one _ ih =>
    cases second with
    | next other rest =>
      cases step_unique one other
      exact ih rest

end

open Quic.RecordAt.Registered (trace)

def ringTrace (b : Buffers) (x : Input) (os : OS) :=
  trace os.profile (b.recordBuffers os.profile x)

theorem recordKey (e : Loaded load a) (h : RecordReady a s) :
    (Quic.RecordAt.ARM64.registered os).publicKey a.calls.record s =
      a.b.recordBuffers os.profile a.x := by

  change Quic.RecordAt.Registered.Public.mk a.calls.record.actualEntry (reg s 0) (reg s 1) (reg s 2) s.sp
    (a.calls.record.actualCall + 4) = _
  rw [← e.located.record,h.connection,h.index,h.out,h.stack,
    recordCall e.located e.link e.incoming.1,BitVec.add_assoc]
  cases os <;> rfl

theorem runRecord (e : Loaded load a) (h : RecordReady a s) (cov : coverage os) :
    ∃ t, Route engine os.profile a.b (children a) [.record (ringTrace a.b a.x os)] s t ∧
      Control a (original a) t ∧ t.pc = a.b.entry + 52 ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = BitVec.ofNat 64 a.x.record := by

  have adm : (Quic.RecordAt.ARM64.registered os).admitted a.calls.record s := recordEntry e h
  obtain ⟨t,path,back,mem,_⟩ := recordDispatch (Quic.RecordAt.ARM64.registered os) cov.1
    a.calls.record s e.input.valid adm (recordWords e h) _ (recordKey e h)
  obtain ⟨ip,sp,live,keep,ambient⟩ := back
  change t.pc = a.calls.record.actualCall + 4 at ip
  rw [recordCall e.located e.link e.incoming.1,BitVec.add_assoc,
    show recordOff os.profile = 48 by cases os <;> rfl] at ip
  change t.mem = s.mem.write64 (reg s 2) (BitVec.ofNat 64 a.x.record) at mem
  rw [h.out] at mem

  obtain ⟨control,result⟩ := locatorReturn (t := t) e h.held sp live (fun i hi => keep i hi.1 hi.2.2.1 hi.2.2.2) ambient mem
  refine ⟨t,.call .record (congrArg some h.pc) ⟨_,path⟩ ⟨cov,adm,path⟩ ?_,control,ip,result⟩
  rintro u ⟨_,other⟩
  exact counted_unique path.1 other.1

end Quic.RecordSent.ARM64
