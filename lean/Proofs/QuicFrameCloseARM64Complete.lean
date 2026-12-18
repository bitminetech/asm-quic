import Proofs.QuicFrameCloseARM64Finish
import Expected.QuicFrameCloseARM64Machine
import Proofs.QuicFrameCloseBaseline
namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem total (e : Loaded load a) (v : DecoderLease a) (d : DrainLease a) :
    ∃ t es, Completed (machine os) a t es ∧ predicted a es := by
  obtain ⟨s,run,ready⟩ := to_decoder e
  have start : Route engine os.profile a.b (children a)
      ((entryLog a.b).map Observation.step) a.initial s :=
    .block run (entryLogScope e)
  obtain ⟨u,decoded,held,pc,fields,bound⟩ := runDecoder e v ready (coverageChecked os)
  have next : u.pc = (buffers a).entry + BitVec.ofNat 64 40 := by
    cases os <;> exact pc
  obtain ⟨xs,t,rest,done,pred,limit⟩ := finish e d held next fields
  exact ⟨t,history a xs,
    ⟨(start.append decoded).append rest,congrArg some done.pc,
      ⟨done.status,done.view.connection e.geometry⟩,
      done.frame.outside,done.abi,historyCost bound limit⟩,xs,pred,rfl⟩

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply implements (m := (machine os)) predicted deterministic
  · intro l a h
    exact ⟨h.1.geometry,h.1.input⟩
  · intro l a h
    exact total h.1 h.2.1 h.2.2
  · intro l a es l' b fs _ _ x y ptr pub
    exact sameHistory ptr pub x y

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.FrameClose.ARM64
