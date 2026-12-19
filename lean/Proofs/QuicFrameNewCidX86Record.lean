import Proofs.QuicFrameNewCidRecord
import Proofs.QuicFrameNewCidX86Unpack

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem args_eq (b : Buffers) (os : OS) :
    b.staged os.profile = frameBase b + 32 := by cases os <;> rfl

theorem spill_keep (e : Loaded load a) {d : Nat} {mem : Bytes}
    (spilled : Spill (saveBase (buffers a)) (saved a) mem)
    (ok : d + 8 ≤ 48) (w : Address) :
    Spill (saveBase (buffers a)) (saved a)
      (written mem (a.b.staged os.profile + BitVec.ofNat 64 d) w) := by
  apply spilled.keep
  intro i hi
  apply wordPreserved
  rw [e.geometry.args_pos _ ok,e.geometry.args_absolute,save_position]
  have g := e.geometry
  have bound : i < 4 := hi
  have size : frame os.profile = 120 := by cases os <;> rfl
  rw [Quic.HeapAlloc.Registered.offset_nat (w := 8) g.frameValid (by change _ ≤ frame os.profile; rw [size]; omega) (by decide)]
  have pos : argOffset os.profile = 32 := by cases os <;> rfl
  rw [pos]
  simp only [buffers]
  omega

end Quic.FrameNewCid.X86_64
