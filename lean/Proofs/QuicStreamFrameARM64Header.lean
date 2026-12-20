import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64WritePair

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

def headerLog (p : Profile) (b : Buffers) (fit : representable b.q) :=
  fieldsLog p b fit ++ pairLog p b fit

theorem headerCost (p : Profile) (b : Buffers) (fit : representable b.q) :
    (headerLog p b fit).length ≤ 110 := by
  have pair : (pairLog p b fit).length = 4 := rfl
  have := fieldsCost p b fit
  rw [headerLog,List.length_append,pair]
  omega

theorem headerScope (e : Loaded l a) (reach : reachesReader a.b.q fit) :
    Scoped os.profile a.b (headerLog os.profile a.b fit) :=
  (fieldsScope e reach).append (pairScope e reach)

theorem writeHeader (e : Loaded l a) (res : CheckedReader a fit s 0) (reach : reachesReader a.b.q fit) :
    ∃ t, Path engine os.profile a.b (headerLog os.profile a.b fit) s t ∧ HeaderReady a fit t := by
  obtain ⟨u,first,both⟩ := writeFields e res reach
  obtain ⟨t,last,ready⟩ := writePair e both
  exact ⟨t,first.append last,ready⟩

end Quic.StreamFrame.ARM64
