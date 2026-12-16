import Proofs.QuicDetectLossARM64Start
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


theorem Control.localStore (e : Loaded l a) (h : Control a s) {m : Bytes}
    (prior : View (buffers a) (arena a s) m) (i : Nat) (fit : i+8 ≤ 64) (v : Address)
    (mem : t.mem = putLocal (buffers a) s.mem i v)
    (live : t.status = .Running) (sp : t.sp = frame (buffers a)) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) m ∧
    getLocal (buffers a) t.mem i = v := by
  have stack := local_frame e.geometry s.mem i fit v
  have saves := h.saved.put e.geometry i fit v
  have read := local_written e.geometry s.mem i fit v
  rw [← mem] at stack saves read
  refine ⟨⟨live,sp,fixed,saves,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,?_,read⟩
  exact View.trans (keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)) prior

structure SpaceStart (a : Invocation os) (s : State) : Prop extends Launched a .space s where
  base : reg s 27 = (buffers a).state
  selector : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  arg : reg s 0 = (buffers a).arg os.profile
  out : reg s 1 = (buffers a).output os.profile
  valid : (space a).toNat < 3
  indexWord : getLocal (buffers a) s.mem 0 = space a
  view : View (buffers a) (arena a s) (arena a a.initial)

end Quic.DetectLoss.Machine.ARM64
