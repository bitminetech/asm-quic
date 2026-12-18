import Proofs.QuicRecordSentX86Lookup

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.RecordAt.Registered (trace)

def ringTrace (b : Buffers) (x : Input) (os : OS) :=
  trace os.profile (b.recordBuffers os.profile x)

theorem recordKey (e : Loaded load a) (h : RecordReady a s) :
    (Quic.RecordAt.X86_64.registered os).publicKey a.calls.record s =
      a.b.recordBuffers os.profile a.x := by

  change Quic.RecordAt.Registered.Public.mk a.calls.record.actualEntry s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
    (a.calls.record.actualCall + 5) = _
  rw [← e.located.record,h.connection,h.index,h.out,h.stack,
    recordCall e.located e.link e.incoming.1,BitVec.add_assoc]
  cases os <;> rfl

theorem runRecord (e : Loaded load a) (h : RecordReady a s) (cov : coverage os) :
    ∃ t, Route engine os.profile a.b (children a) [.record (ringTrace a.b a.x os)] s t ∧
      Control a (original a) t ∧ t.rip = a.b.entry + 44 ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = BitVec.ofNat 64 a.x.record := by

  have adm : (Quic.RecordAt.X86_64.registered os).admitted a.calls.record s := ⟨recordEntry e h⟩
  obtain ⟨t,path,back,mem,_⟩ := recordDispatch (Quic.RecordAt.X86_64.registered os) cov.1
    a.calls.record s e.input.valid adm (recordWords e h) _ (recordKey e h)
  obtain ⟨ip,sp,live,keep,ambient⟩ := back
  change t.rip = a.calls.record.actualCall + 5 at ip
  rw [recordCall e.located e.link e.incoming.1,BitVec.add_assoc,
    show recordOff os.profile = 39 by cases os <;> rfl] at ip
  change t.mem = s.mem.writeSize .q s.regs.rdx (BitVec.ofNat 64 a.x.record) at mem
  rw [h.out] at mem

  change t.regs.rsp = s.regs.rsp + 8 at sp
  rw [h.sp] at sp
  have sp' : t.regs.rsp = frameBase a.b := by rw [sp]; bv_omega

  obtain ⟨control,result⟩ := locatorReturn (t := t) e h.held sp' live keep ambient mem
  refine ⟨t,.call .record (congrArg some h.pc) ⟨_,path⟩ ⟨cov,adm,path⟩ ?_,control,ip,result⟩
  rintro u ⟨_,other⟩
  exact Option.some.inj (path.1.symm.trans other.1)

end Quic.RecordSent.X86_64
