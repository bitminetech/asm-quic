import Proofs.QuicOnLossTimerRISCV64ProbeEnd
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerRISCV64TimerEnv
import Expected.QuicOnLossTimerRISCV64TimerRun

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}

structure TimerStart (a : Invocation) (k : ArmSite) (s : RAMMachine) : Prop where
  writes : Framed a s
  oldConn : HasWord s 9 a.b.connection
  pc : s.regs.get? .PC = some (a.b.child .timer)
  link : s.regs.get? .x1 = some (a.b.resume .linuxRV k.index)
  sp : s.regs.get? .x2 = some (a.b.childSP .linuxRV)
  conn : s.regs.get? .x10 = some a.b.connection
  now : s.regs.get? .x11 = some (a.b.clock)

theorem timer_target (e : Loaded l a) (u : TimerPlacement a.calls k) :
    u.load.base = a.b.child .timer ∧ u.load.ret = a.b.resume .linuxRV k.index :=
  ⟨u.base e.bound,u.returns e.bound⟩

theorem timer_values (e : Loaded l a) {m : Bytes} (v : View (buffers a) (bytes a s) m) :
    SetLossTimer.RFC9002.inputsAt (fun v => mappedBytes (mapping a s) v 8) a.b.connection (a.b.clock) =
      timers a.b m :=
  timer_inputs e.geometry v _ (fun _ fit => mappedWord (m := bytes a s) (subvalid e.geometry.state fit) rfl)

theorem timer_geometry (e : Loaded l a)
    (img : TimerImage (buffers a) u (mappedRead a.physical a.initial) (fun _ => True)) :
    SetLossTimer.RFC9002.Registered.Geometry u.load ((buffers a).childSP .linuxRV)
      a.b.connection (a.b.clock) :=
  e.geometry.timer_layout img

theorem TimerStart.bound (h : TimerStart a k s) (e : Loaded l a)
    (img : TimerImage (buffers a) u (mappedRead a.physical a.initial) (fun _ => True))
    (im : readsImage (mappedRead a.physical a.initial) (buffers a).entry (fetchImage .linuxRV)) :
    SetLossTimer.RFC9002.Registered.Binding u.load (mappedRead a.physical s) (fun _ => True) :=
  img.bind e.geometry e.bound im (by
      intro v out
      have b := h.writes.2 v ⟨fun h => out (.inl h),fun h => out (.inr h)⟩
      simp only [bytes,mappedBytesView,if_pos (BitVec.isLt v),BitVec.ofNat_toNat,BitVec.setWidth_eq] at b
      exact congrArg UInt8.toBitVec b) (fun _ h => h)


end Quic.OnLossTimer.RISCV64
