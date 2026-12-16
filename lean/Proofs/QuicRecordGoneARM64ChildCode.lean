import Expected.QuicRecordGoneARM64Install
import Proofs.QuicRefAckedARM64Memory
import Proofs.QuicRefLostARM64Memory
import Proofs.QuicRecordGoneARM64Create
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i : Nat} {d : Children l} {k : Site}

theorem FrameStart.wrapper (h : FrameStart a k s i) (e : Loaded l a) (z : SpaceEnv a d) :
    readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
  let p := buffers a
  intro i hi
  rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
  exact z.wrapper i hi

theorem FrameStart.imageAck (h : FrameStart a .ack s i) (z : AckImage a d) :
    RefAcked.ARM64.HasImage (d.load .ack).actualEntry s.mem := by
  apply RefAcked.ARM64.keep_image h.writes z.image
  intro j hj
  have pos : j < ((ackBuffers (buffers a) d).code os.profile).size := by
    cases os <;> exact hj
  have here := address_inside _ z.installed.valid pos
  rintro (state|stack)
  · exact z.installed.arena _ state here
  · exact z.installed.stack _ (stack_in stack) here

theorem FrameStart.imageLoss (h : FrameStart a .loss s i) (z : LossImage a d) :
    RefLost.ARM64.HasImage (d.load .loss).actualEntry s.mem := by
  apply RefLost.ARM64.keep_image h.writes z.image
  intro j hj
  have pos : j < ((lossBuffers (buffers a) d).code os.profile).size := by
    cases os <;> exact hj
  have here := address_inside _ z.installed.valid pos
  rintro (state|stack)
  · exact z.installed.arena _ state here
  · exact z.installed.stack _ (stack_in stack) here

end Quic.RecordGone.ARM64