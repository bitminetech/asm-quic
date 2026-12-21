import Proofs.QuicOnAckX86Validation
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckX86TimerEnv
import Expected.QuicOnAckX86TimerRun

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.X86_64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

structure TimerStart (a : Invocation os) (s : Cpu) : Prop where
  writes : Framed a s
  pc : s.rip = a.b.child .timer
  link : s.mem.readSize .q s.regs.rsp = resume a.b .timer
  sp : s.regs.rsp = childSP os.profile a.b
  running : s.ms = none
  clear : s.flags.df = false
  conn : s.regs.rdi = a.b.connection
  now : s.regs.rsi = a.b.clock

theorem timer_target (e : Loaded l a) (u : TimerPlacement a.calls) :
    u.load.base = a.b.child .timer ∧ u.load.ret = resume a.b .timer :=
  ⟨u.base e.located e.link,(u.returns e.incoming.1 e.located e.link).trans (by cases os <;> rfl)⟩

theorem timer_values (e : Loaded l a) {m : Bytes} (v : View (buffers a) (bytes s.mem) m) :
    SetLossTimer.RFC9002.inputsAt (s.mem.readSize .q) a.b.connection (a.b.clock) =
      timers a.b m :=
  timer_inputs e.geometry v _ (fun _ fit => read_word _ _ (subvalid e.geometry.state fit))

theorem timer_geometry (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable) :
    SetLossTimer.RFC9002.Registered.Geometry u.load (childSP os.profile (buffers a))
      a.b.connection (a.b.clock) :=
  e.geometry.timer_layout img

theorem TimerStart.bound (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable)
    (im : readsImage a.initial.mem.read (buffers a).entry (fetchImage os.profile)) :
    SetLossTimer.RFC9002.Registered.Binding u.load s.mem.read a.executable :=
  img.bind e.geometry e.incoming.1 e.located e.link im h.writes (fun _ h => h)


end Quic.OnAck.X86_64
