import Proofs.QuicOnLossTimerX86ProbeEnd
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerX86TimerEnv
import Expected.QuicOnLossTimerX86TimerRun

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}

structure TimerStart (a : Invocation os) (k : ArmSite) (s : Cpu) : Prop where
  writes : Framed a s
  pc : s.rip = a.b.child .timer
  link : s.mem.readSize .q s.regs.rsp = a.b.resume os.profile k.index
  sp : s.regs.rsp = a.b.childSP os.profile
  running : s.ms = none
  clear : s.flags.df = false
  conn : s.regs.rdi = a.b.connection
  now : s.regs.rsi = a.b.clock

theorem timer_target (e : Loaded l a) (u : TimerPlacement a.calls k) :
    u.load.base = a.b.child .timer ∧ u.load.ret = a.b.resume os.profile k.index :=
  ⟨u.base e.bound,u.returns e.bound⟩

theorem timer_values (e : Loaded l a) {m : Bytes} (v : View (buffers a) (bytes s.mem) m) :
    SetLossTimer.RFC9002.inputsAt (s.mem.readSize .q) a.b.connection (a.b.clock) =
      timers a.b m :=
  timer_inputs e.geometry v _ (fun _ fit => read_word _ _ (subvalid e.geometry.state fit))

theorem timer_geometry (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable) :
    SetLossTimer.RFC9002.Registered.Geometry u.load ((buffers a).childSP os.profile)
      a.b.connection (a.b.clock) :=
  e.geometry.timer_layout img

theorem TimerStart.bound (h : TimerStart a k s) (e : Loaded l a)
    (img : TimerImage (buffers a) u a.initial.mem.read a.executable)
    (im : readsImage a.initial.mem.read (buffers a).entry (fetchImage os.profile)) :
    SetLossTimer.RFC9002.Registered.Binding u.load s.mem.read a.executable :=
  img.bind e.geometry e.bound im h.writes (fun _ h => h)


end Quic.OnLossTimer.X86_64
