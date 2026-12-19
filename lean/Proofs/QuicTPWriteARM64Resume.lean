import Proofs.QuicTPWriteReload
import Proofs.QuicTPWriteARM64CopyRun

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

def resumeOffset (k : Fin 6) : Nat := ([84, 160, 236, 312, 388, 464] : List Nat)[k.val]

theorem resumeCopy (k : Fin 6) : resumeOffset k + 20 = moveBase (integerIndex k) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem resumeAt0 (e : Loaded l a) (h : At a s (resumeOffset k + 0)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (resumeOffset k + 0),4,(observe (buffers a).entry 21 s).data⟩] s (opb4000040 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site21 e h
  · exact site40 e h
  · exact site59 e h
  · exact site78 e h
  · exact site97 e h
  · exact site116 e h

theorem resumeAt8 (e : Loaded l a) (h : At a s (resumeOffset k + 8))
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+24) 8 = true) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (resumeOffset k + 8),4,(observe (buffers a).entry 23 s).data⟩] s (opf9400fe0 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site23 e h h0 h1
  · exact site42 e h h0 h1
  · exact site61 e h h0 h1
  · exact site80 e h h0 h1
  · exact site99 e h h0 h1
  · exact site118 e h h0 h1

theorem resumeAt12 (e : Loaded l a) (h : At a s (resumeOffset k + 12)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (resumeOffset k + 12),4,(observe (buffers a).entry 24 s).data⟩] s (op9100a3e1 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site24 e h
  · exact site43 e h
  · exact site62 e h
  · exact site81 e h
  · exact site100 e h
  · exact site119 e h

theorem resumeAt16 (e : Loaded l a) (h : At a s (resumeOffset k + 16))
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (resumeOffset k + 16),4,(observe (buffers a).entry 25 s).data⟩] s (opf94013e2 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site25 e h h0 h1
  · exact site44 e h h0 h1
  · exact site63 e h h0 h1
  · exact site82 e h h0 h1
  · exact site101 e h h0 h1
  · exact site120 e h h0 h1

end Quic.TPWrite.ARM64
