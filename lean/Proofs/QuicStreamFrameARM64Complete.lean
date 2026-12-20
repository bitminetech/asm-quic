import Proofs.QuicStreamFrameDecision
import Expected.QuicStreamFrameARM64Images
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Handler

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

theorem pairedRuns {k : Load os.profile} {d : Invocation os}
    (e : Loaded l a) (f : Loaded k d) (i : Images a ring) (j : Images d ring)
    (layout : a.b = d.b) (links : a.calls = d.calls)
    (agree : HeaderAgreement a.b (bytes a.initial.mem) (bytes d.initial.mem) a.publicHeader) :
    ∃ (log : Trace) (x y : Arm64.State), Complete a (children i) log x ∧ Complete d (children j) log y ∧
      SameOutput a.b.q (answer a.b (bytes a.initial.mem)) (answer d.b (bytes d.initial.mem)) := by
  obtain ⟨es,left,⟨x,h⟩,_⟩ := singleRun e i
  obtain ⟨fs,right,⟨y,w⟩,_⟩ := singleRun f j
  have shared : schedule os.profile a.b a.calls ring (choose a.b (bytes a.initial.mem) es) =
      schedule os.profile d.b d.calls ring (choose d.b (bytes d.initial.mem) fs) ∧
      SameOutput a.b.q (answer a.b (bytes a.initial.mem)) (answer d.b (bytes d.initial.mem)) := by
    rw [← layout] at right
    obtain ⟨decision,same⟩ := Informed.paired (readerVerified os) left right agree
    rw [← layout,← links,decision]
    exact ⟨rfl,same⟩
  rw [← shared.1] at w
  exact ⟨_,x,y,h,w,shared.2⟩

end Quic.StreamFrame.ARM64
