import Expected.QuicRecordGoneX86Install
import Proofs.QuicRecordGoneX86Create
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {i : Nat} {d : Children l} {k : Site}

theorem FrameStart.wrapper (h : FrameStart a k s i) (e : Loaded l a) :
    readsImage s.mem.read (buffers a).entry (fetchImage os.profile) := by
  let p := buffers a
  apply h.writes.image
  · have same : fetchImage os.profile = x86Image := by cases os <;> rfl
    rw [same]
    simpa only [buffers,e.caller] using e.wrapperImage
  intro i hi
  exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)

theorem FrameStart.imageAck (h : FrameStart a .ack s i) (z : AckImage a d) :
    readsImage s.mem.read (d.load .ack).actualEntry RefAcked.Registered.x86Image := by
  apply h.writes.image z.image
  intro j hj
  have pos : j < ((ackBuffers (buffers a) d).code os.profile).size := by
    cases os <;> exact hj
  have here := address_inside _ z.installed.valid pos
  rintro (state|stack)
  · exact z.installed.arena _ state here
  · exact z.installed.stack _ (stack_in stack) here

theorem FrameStart.imageLoss (h : FrameStart a .loss s i) (z : LossImage a d) :
    readsImage s.mem.read (d.load .loss).actualEntry RefLost.Registered.x86Image := by
  apply h.writes.image z.image
  intro j hj
  have pos : j < ((lossBuffers (buffers a) d).code os.profile).size := by
    cases os <;> exact hj
  have here := address_inside _ z.installed.valid pos
  rintro (state|stack)
  · exact z.installed.arena _ state here
  · exact z.installed.stack _ (stack_in stack) here

end Quic.RecordGone.X86_64