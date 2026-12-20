import Proofs.QuicStreamFrameARM64RefHead
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64RefTail

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

def recordLog (p : Profile) (b : Buffers) : List Event :=
  refHeadLog p b ++ refTailLog p b

theorem recordScope (e : Loaded l a) :
    Scoped os.profile a.b (recordLog os.profile a.b) :=
  (refHeadScope e).append (refTailScope e)

theorem stageRecord (e : Loaded l a) (w : HeaderReady a fit s) :
    ∃ t, Path engine os.profile a.b (recordLog os.profile a.b) s t ∧ BeforeAdd a fit t := by
  obtain ⟨u,head,ready⟩ := writeRefHead e w
  obtain ⟨v,tail,done⟩ := writeRefTail e ready
  exact ⟨v,head.append tail,done⟩

end Quic.StreamFrame.ARM64
