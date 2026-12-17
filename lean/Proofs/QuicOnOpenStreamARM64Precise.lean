import Proofs.QuicStreamNewARM64Complete

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem precise_return {es : List Event} (e : Loaded load a)
    (w : Completed (machine os).model load a es t) :
    Done a (result a.input.layout (original a) (request a)) t := by
  obtain ⟨u,start,call⟩ := enter e
  obtain ⟨v,allocation,post,inside,limit⟩ := execute_allocator e call
  obtain ⟨z,finish,done,ending⟩ := finish_path e post
  have path := (start.append allocation).append finish
  have same := (first_return (t := z) (fs := _) e w
    ⟨path.forget,congrArg some done.pc⟩).2
  exact same.symm ▸ done

end Quic.StreamNew.ARM64
