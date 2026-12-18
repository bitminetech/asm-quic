import Proofs.QuicOnStreamFrameARM64LimitBytes
import Proofs.QuicOnStreamFrameLimitPost


namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem Limited.frame (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0)
    (d : Limited a s t) :
    MemoryFrame (Writable os.profile (buffers a)) s.mem t.mem := by
  have g := e.geometry
  have stream := (streamCell a.input g nz 320 (by decide)).hit
  have owner := (ownerCell a.input g nz 2136 (by decide)).hit
  have finalSize := (streamCell a.input g nz 328 (by decide)).hit
  have st (m : Memory) (w : Address) :=
    MemoryFrame.word m _ w (fun _ hi => g.write_byte (.inr (.inl stream)) hi)
  have co (m : Memory) (w : Address) :=
    MemoryFrame.word m _ w (fun _ hi => g.write_byte (.inr (.inl owner)) hi)
  have fs (m : Memory) (w : Address) :=
    MemoryFrame.word m _ w (fun _ hi => g.write_byte (.inr (.inl finalSize)) hi)
  have out (m : Memory) (w : Address) :=
    MemoryFrame.word m _ w (fun _ hi => g.write_byte (.inl g.answerWords.1) hi)
  rw [d.memory]
  unfold Quic.RxLimits.ARM64.modifiedMemory
  dsimp only
  split <;> split
  · exact MemoryFrame.trans (MemoryFrame.trans (MemoryFrame.trans (st _ _) (co _ _)) (fs _ _)) (out _ _)
  · exact MemoryFrame.trans (fs _ _) (out _ _)
  · exact MemoryFrame.trans (MemoryFrame.trans (st _ _) (co _ _)) (out _ _)
  · exact out _ _

theorem Limited.effects {m : Bytes} (e : Loaded load a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena)
    (slot : wordAt m (a.b.output+8) = selected a.input)
    (d : Limited a s t) :
    Framed a t ∧ Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
    CheckedLimits a.input (bytes t.mem) := by
  have g := e.geometry
  have eff := d.bytes_eq e nz
  have agree := (k.view.agree g).trans same
  refine ⟨?_,?_,checkLimits a.input g nz agree (k.offsetWord.trans slot) eff⟩
  · exact k.frame.extend (d.frame e nz)
  · intro i hi
    exact (limitSaved a.input g nz agree eff (save_cell e i hi).read).trans (k.spill i hi)

end Quic.OnStreamFrame.ARM64
