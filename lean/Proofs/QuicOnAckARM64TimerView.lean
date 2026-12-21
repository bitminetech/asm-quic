import Proofs.QuicOnAckARM64Validation
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckARM64TimerEnv
import Expected.QuicOnAckARM64TimerRun

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.ARM64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

structure TimerStart (a : Invocation os) (s : Arm64.State) : Prop where
  writes : Framed a s
  pc : s.pc = a.b.child .timer
  link : reg s 30 = resume a.b .timer
  sp : s.sp = childSP os.profile a.b
  running : s.status = .Running
  conn : reg s 0 = a.b.connection
  now : reg s 1 = a.b.clock

theorem timer_target (e : Loaded l a) (u : TimerPlacement a.calls) :
    u.load.base = a.b.child .timer ∧ u.load.ret = resume a.b .timer :=
  ⟨u.base e.located e.link,(u.returns e.incoming.1 e.located e.link).trans (by cases os <;> rfl)⟩

theorem timer_values (e : Loaded l a) {m : Bytes} (v : View (buffers a) (bytes s.mem) m) :
    SetLossTimer.RFC9002.inputsAt s.mem.read64 a.b.connection (a.b.clock) =
      timers a.b m :=
  timer_inputs e.geometry v _ (fun _ fit => read_word _ _ (subvalid e.geometry.state fit))

theorem timer_geometry (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true)) :
    SetLossTimer.RFC9002.Registered.Geometry u.load (childSP os.profile (buffers a))
      a.b.connection (a.b.clock) :=
  e.geometry.timer_layout img

theorem TimerStart.bound (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read8 (fun v => a.initial.mem.canExec v 1 = true))
    (im : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)) :
    SetLossTimer.RFC9002.Registered.Binding u.load s.mem.read8 (fun v => s.mem.canExec v 1 = true) :=
  img.bind e.geometry e.incoming.1 e.located e.link im (MemoryFrame.outside h.writes) (fun v hv => (MemoryFrame.executable h.writes v 1).trans hv)


end Quic.OnAck.ARM64
