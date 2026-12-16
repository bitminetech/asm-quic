import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CCGate
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

def ccStageTrace (_ : Buffers) : List Event := []

theorem cc_stage (_ : Loaded l a) (h : CCFrame a s 644) :
    ∃ t, Steps (buffers a).entry (ccStageTrace (buffers a)) s t ∧
      CCFrame a t 644 ∧ t.mem.readSize .q (slot (buffers a) 24) = lossWord a.input.x := by
  exact ⟨s,.stop s,h,h.latest⟩

end Quic.DetectLoss.Machine.X86_64
