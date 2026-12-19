import Proofs.QuicFrameNewCidBaseline
import Expected.QuicFrameNewCidRISCV64Machine
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Permission

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

theorem done_report (e : Loaded load a) (fin : Finished a t) :
    (machine.cpu.pc t = some a.b.ret) ∧ Report machine a t ∧
      (∀ v : Quic.Baseline.Address, untouched .linuxRV a.b v →
        machine.memory a t v.toNat = original a v.toNat) ∧ restores a t := by
  rcases fin with ⟨bad,done⟩ | ⟨h,_,ok,parsed,done⟩
  · refine ⟨done.pc,?_,done.frame.2,done.abi⟩
    change reported a.b (original a)  (bytes a t) (reg t .x10)
    rw [done.status]
    exact report_bad e.geometry bad done.view
  · refine ⟨done.pc,?_,done.frame.2,done.abi⟩
    change reported a.b (original a) (bytes a t) (reg t .x10)
    rw [done.status]
    exact report_ok e.geometry h ok.seqBound ok.fits parsed (entries a) rfl
      (decideFrame (entries a) h.seq h.prior) rfl done.view

theorem completion (e : Loaded load a) :
    ∃ t, Completed machine a t (traceFor machine wholeLog a) := by
  obtain ⟨t,path,fin⟩ := execute e
  obtain ⟨stop,report,preserve,abi⟩ := done_report e fin
  have safe := wholeLogSafe e (entries a) (metadata a.b (original a))
  exact ⟨t,stop,report,preserve,abi,⟨path,safe.scope⟩,safe.steps⟩

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) wholeLog deterministic
  · exact fun _ _ e => e.geometry
  · exact fun _ _ e => completion e

theorem linux_equal : LinuxExpected := verified

end Quic.FrameNewCid.RISCV64
