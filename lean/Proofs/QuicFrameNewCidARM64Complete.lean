import Proofs.QuicFrameNewCidBaseline
import Expected.QuicFrameNewCidARM64Machine
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Permission

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

theorem done_report (e : Loaded load a) (fin : Finished a t) :
    ((machine os).cpu.pc t = some a.b.ret) ∧ Report (machine os) a t ∧
      (∀ v : Quic.Baseline.Address, untouched os.profile a.b v →
        (machine os).memory a t v.toNat = original a v.toNat) ∧ restores a t := by
  rcases fin with ⟨bad,done⟩ | ⟨h,_,ok,parsed,done⟩
  · refine ⟨congrArg some done.pc,?_,done.frame.outside,done.abi⟩
    change reported a.b (original a) (bytes t.mem) (reg t 0)
    rw [done.status]
    exact report_bad e.geometry bad done.view
  · refine ⟨congrArg some done.pc,?_,done.frame.outside,done.abi⟩
    change reported a.b (original a) (bytes t.mem) (reg t 0)
    rw [done.status]
    exact report_ok e.geometry h ok.seqBound ok.fits parsed (entries a) rfl
      (decideFrame (entries a) h.seq h.prior) rfl done.view

theorem completion (e : Loaded load a) :
    ∃ t, Completed (machine os) a t (traceFor (machine os) (wholeLog os) a) := by
  obtain ⟨t,path,fin⟩ := execute e
  obtain ⟨stop,report,preserve,abi⟩ := done_report e fin
  have safe := wholeLogSafe e (entries a) (metadata a.b (original a))
  exact ⟨t,stop,report,preserve,abi,⟨path,safe.scope⟩,safe.steps⟩

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply implements (m := (machine os)) (wholeLog os) deterministic
  · exact fun _ _ e => e.geometry
  · exact fun _ _ e => completion e

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.FrameNewCid.ARM64
