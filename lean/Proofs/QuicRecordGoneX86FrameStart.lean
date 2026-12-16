import Proofs.QuicRecordGoneX86LossSetup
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


structure FrameStart (a : Invocation os) (k : Site) (s : Cpu) (i : Nat) : Prop extends Launched a k s where
  base : s.regs.r15 = (buffers a).state
  recPtr : s.regs.rbp = (recordPtr a)
  connPtr : s.regs.rbx = conn a
  ack : s.regs.r12 = (acked a)
  cursor : getLocal (buffers a) s.mem 0 = offsetWord a i
  remaining : s.mem.readSize .q (frame (buffers a) + 8) = left a i
  stateArg : s.regs.rdi = (buffers a).state
  requestArg : s.regs.rsi = (buffers a).arg os.profile
  first : getLocal (buffers a) s.mem 0 = offsetWord a i
  extra : k = .loss → getLocal (buffers a) s.mem 8 = conn a ∧
    getLocal (buffers a) s.mem 16 = pn a

theorem frame_start (e : Loaded l a) (targets : Targets (buffers a)) {i : Nat} (k : Site)
    (h : Prepared a s i (callOffset k))
    (extra : k = .loss → getLocal (buffers a) s.mem 8 = conn a ∧
      getLocal (buffers a) s.mem 16 = pn a) :
    let t := launch (buffers a) k s
    Steps (buffers a).entry [callEvent (buffers a) k] s t ∧ FrameStart a k t i ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  obtain ⟨call,entered,view⟩ := launch_site e targets h.toControl k h.pc
  refine ⟨call,⟨entered,
    h.base,
    h.recPtr,
    h.connPtr,
    h.ack,
    (pushed_keep p s.mem (linkPC p k) (i := 32) (by decide)).trans h.cursor,
    (pushed_keep p s.mem (linkPC p k) (i := 8) (by decide)).trans h.remaining,
    h.stateArg,
    h.requestArg,
    (pushed_keep p s.mem (linkPC p k) (i := 32) (by decide)).trans h.first,?_⟩,view⟩
  intro eq
  exact ⟨(pushed_keep p s.mem (linkPC p k) (i := 40) (by decide)).trans (extra eq).1,
    (pushed_keep p s.mem (linkPC p k) (i := 48) (by decide)).trans (extra eq).2⟩

end Quic.RecordGone.X86_64