import Proofs.QuicOnAckRISCV64Validation
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckRISCV64TimerEnv
import Expected.QuicOnAckRISCV64TimerRun

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.RISCV64.WordRAM

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

structure TimerStart (a : Invocation) (s : RAMMachine) : Prop where
  writes : CallFrame a s s
  present : ∀ q ∈ [Register.x18,.x19,.x20], (s.regs.get? q).isSome
  oldConn : HasWord s 9 a.b.connection
  pc : s.regs.get? .PC = some (a.b.child .timer)
  link : s.regs.get? .x1 = some (resume a.b .timer)
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  conn : s.regs.get? .x10 = some a.b.connection
  now : s.regs.get? .x11 = some (a.b.clock)

theorem timer_target (e : Loaded l a) (u : TimerPlacement a.calls) :
    u.load.base = a.b.child .timer ∧ u.load.ret = resume a.b .timer :=
  ⟨u.base e.located e.link,(u.returns e.incoming.1 e.located e.link).trans (by rfl)⟩

theorem timer_values (e : Loaded l a) {m : Bytes} (v : View (buffers a) (bytes a s) m) :
    SetLossTimer.RFC9002.inputsAt (fun v => mappedBytes (mapping a s) v 8) a.b.connection (a.b.clock) =
      timers a.b m :=
  timer_inputs e.geometry v _ (fun _ fit => mappedWord (m := bytes a s) (subvalid e.geometry.state fit) rfl)

theorem timer_geometry {s : RAMMachine} (e : Loaded l a)
    (img : TimerImage (buffers a) u (mappedRead a.physical s) a.executable) :
    SetLossTimer.RFC9002.Registered.Geometry u.load (childSP .linuxRV (buffers a))
      a.b.connection (a.b.clock) :=
  e.geometry.timer_layout img

theorem TimerStart.bound (h : TimerStart a s) (e : Loaded l a)
    (img : TimerImage (buffers a) u (mappedRead a.physical s) a.executable)
    (im : readsImage (mappedRead a.physical s) (buffers a).entry (fetchImage .linuxRV)) :
    SetLossTimer.RFC9002.Registered.Binding u.load (mappedRead a.physical s) a.executable :=
  img.bind e.geometry e.incoming.1 e.located e.link im (fun _ _ => rfl) (fun _ h => h)

end Quic.OnAck.RISCV64
