import Proofs.QuicPeerStreamX86History
import Expected.QuicPeerStreamX86Machine
import Proofs.QuicPeerStreamBaseline

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem total (e : Loaded load a) (lease : LookupLease a) (grant : CreateLease a) :
    ∃ t es, Completed (machine os) a t es ∧ es = history a := by
  obtain ⟨t,m,path,bound,done,same,code,offset⟩ := finished e lease grant
  refine ⟨t,history a,⟨path,congrArg some done.pc,
    ⟨done.status,same,?_,?_,validActual a.input same⟩,
    done.frame.outside,done.abi,bound⟩,rfl⟩
  · unfold outputWord
    rw [Nat.add_zero]
    exact code
  · unfold wordAt at offset
    rw [e.geometry.answerWords.2.2.1] at offset
    exact offset

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply implements (m := (machine os)) (fun a es => es = history a) deterministic
  · intro l a h
    exact ⟨h.1.geometry,h.2.2.heap⟩
  · intro l a h
    exact total h.1 h.2.1 h.2.2
  · intro l a es l' d fs _ _ x y pub
    exact x.trans ((history_public pub).trans y.symm)

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.PeerStream.X86_64
