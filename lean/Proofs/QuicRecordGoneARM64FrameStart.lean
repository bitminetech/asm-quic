import Proofs.QuicRecordGoneARM64LossSetup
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


structure FrameStart (a : Invocation os) (k : Site) (s : State) (i : Nat) : Prop extends Launched a k s where
  base : reg s 27 = (buffers a).state
  recPtr : reg s 20 = (recordPtr a)
  connPtr : reg s 19 = (connection a)
  ack : reg s 21 = (acked a)
  detail : reg s 22 = packed a
  cursor : reg s 25 = framePtr a i
  remaining : reg s 24 = left a i
  stateArg : reg s 0 = (buffers a).state
  requestArg : reg s 1 = (buffers a).arg os.profile
  first : getLocal (buffers a) s.mem 0 = offsetWord a i
  extra : k = .loss → getLocal (buffers a) s.mem 8 = conn a ∧
    getLocal (buffers a) s.mem 16 = pn a

theorem frame_start (e : Loaded l a) {i : Nat} (k : Site)
    (h : Prepared a s i (callOffset k))
    (extra : k = .loss → getLocal (buffers a) s.mem 8 = conn a ∧
      getLocal (buffers a) s.mem 16 = pn a) :
    let t := launch (buffers a) k s
    Steps (buffers a).entry [callEvent (buffers a) k] s t ∧ FrameStart a k t i ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  obtain ⟨call,entered,view⟩ := launch_site e h.toControl k h.pc
  refine ⟨call,⟨entered,
    h.base,
    h.recPtr,
    h.connPtr,
    h.ack,
    h.detail,
    h.cursor,
    h.remaining,
    h.stateArg,
    h.requestArg,
    h.first,?_⟩,view⟩
  exact extra

end Quic.RecordGone.ARM64