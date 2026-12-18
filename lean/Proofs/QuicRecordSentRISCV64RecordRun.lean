import Proofs.QuicRecordSentRISCV64Lookup

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.RecordAt.Registered (trace)

def ringTrace (b : Buffers) (x : Input) :=
  trace .linuxRV (b.recordBuffers .linuxRV x)

theorem recordKey (e : Loaded load a) (h : RecordReady a s) :
    (Quic.RecordAt.RISCV64.registered).publicKey a.calls.record ⟨recordContext e h,s⟩ =
      a.b.recordBuffers .linuxRV a.x := by

  change Quic.RecordAt.Registered.Public.mk a.calls.record.actualEntry (a.b.conn a.x)
    (a.b.conn a.x + 2216) (a.b.locator .linuxRV) (frameBase a.b) (a.calls.record.actualCall + 4) = _
  rw [← e.located.record,recordCall e.located e.link e.incoming.1,BitVec.add_assoc]
  have stack : frameBase a.b = a.b.childSP .linuxRV := by
    change frameBase a.b = frameBase a.b - 0
    bv_omega
  rw [stack]
  rfl

theorem runRecord (e : Loaded load a) (h : RecordReady a s) (cov : coverage) :
    ∃ t, Route engine .linuxRV a.b (children a) [.record (ringTrace a.b a.x)] s t ∧
      Control a (original a) t ∧ t.regs.get? .PC = some (a.b.entry + 56) ∧
      wordAt (bytes a t) (a.b.locator .linuxRV) = BitVec.ofNat 64 a.x.record := by

  let c := recordContext e h
  have adm := recordEntry e h
  obtain ⟨⟨ctx,t⟩,path,back,mem,_⟩ := recordDispatch Quic.RecordAt.RISCV64.registered cov.1
    a.calls.record ⟨c,s⟩ e.input.valid adm (recordInput e h) _ (recordKey e h)
  obtain ⟨eq,steps,events,fetch⟩ := path
  change ctx = c at eq
  subst ctx
  obtain ⟨ip,keep⟩ := back
  change t.regs.get? .PC = some (a.calls.record.actualCall + 4) at ip
  rw [recordCall e.located e.link e.incoming.1,BitVec.add_assoc] at ip
  have preserved (r : Register) (hr : Preserved r) : t.regs.get? r = s.regs.get? r := by
    refine keep r ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro eq; subst r; rcases hr with no|yes
    all_goals first | exact no (by simp [duringCall, volatileReg, ScratchRegister]) | revert yes; decide
  obtain ⟨control,result⟩ := locatorReturn e h.held preserved (w := BitVec.ofNat 64 a.x.record) mem
  refine ⟨t,.call .record h.pc steps ⟨cov,c,adm,⟨rfl,steps,events,fetch⟩,fun _ => rfl⟩ ?_,
    control,ip,result⟩
  intro u other
  change (Quic.RecordAt.RISCV64.retireSteps 15).run s = .ok true u at other
  have same := steps.symm.trans other
  cases same
  rfl

end Quic.RecordSent.RISCV64
