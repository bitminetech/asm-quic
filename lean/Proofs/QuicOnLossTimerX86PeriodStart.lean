import Proofs.QuicPTOPeriodUncappedX86_64Baseline
import Proofs.QuicOnLossTimerX86SpaceChild
import Expected.QuicOnLossTimerX86PeriodEnv
import Proofs.QuicOnLossTimerPeriodGeometry
import Proofs.QuicOnLossTimerWords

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

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {x : Address}

structure PeriodStart (a : Invocation os) (x : Address) (s : Cpu) : Prop where
  framed : Framed a s
  pc : s.rip = a.b.child .period
  link : s.mem.readSize .q s.regs.rsp = a.b.resume os.profile 5
  sp : s.regs.rsp = a.b.childSP os.profile
  running : s.ms = none
  clear : s.flags.df = false
  conn : s.regs.rdi = a.b.connection
  arg : s.regs.rsi = a.b.work os.profile
  out : s.regs.rdx = a.b.work os.profile + 8
  index : s.mem.readSize .q (a.b.work os.profile) = x

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

theorem PeriodStart.image (h : PeriodStart a x s) (e : Loaded load a) :
    readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
  have im := (h.framed.text e).wrapper
  cases os <;> exact im

theorem PeriodStart.child (h : PeriodStart a x s) (e : Loaded load a) (z : PeriodEnv a) :
    PTOPeriodUncapped.X86_64.memoryImage (a.b.child .period) s.mem = PTOPeriodUncapped.X86_64.byteImage := by
  apply z.image
  · intro v hv
    apply h.framed
    rintro (state|scratch)
    · exact z.state v state hv
    · exact z.stack v (submem (Geometry.scratchStack _ _) scratch) hv


theorem period_profile (os : OS) : periodProfile os.profile = (periodOS os).profile := by
  cases os <;> rfl

theorem period_equal (os : OS) :
    Equal (PTOPeriodUncapped.Registered.requirements (periodOS os).profile
      (PTOPeriodUncapped.X86_64.model (periodOS os))) := by
  cases os with
  | linux => exact PTOPeriodUncapped.X86_64.linux_baseline_equal
  | macos => exact PTOPeriodUncapped.X86_64.macos_baseline_equal
  | windows => exact PTOPeriodUncapped.X86_64.windows_baseline_equal

end Quic.OnLossTimer.X86_64
