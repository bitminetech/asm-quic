import Expected.QuicOnCloseRISCV64
import Expected.QuicOnCloseHandoff
import Expected.QuicConnCloseRISCV64Baseline

noncomputable section
namespace Quic.OnClose.RVBody
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)
open Quic.PTOPeriodUncapped (apart extent connectionSize smoothOffset varianceOffset countOffset delayOffset)
open Quic.ConnClose (flagsOffset stateOffset errorOffset reasonOffset)
open Quic.Lookup (atByte)

def placement (c : Call) : Quic.CloseTimer.RISCV64.Placement :=
  ⟨c.g.physical,c.g.d.d.w.executable,c.g.d.d.w.readable⟩
def timer (c : Call) (s : RAMMachine) : Quic.CloseTimer.RISCV64.Call :=
  ⟨s,c.g.d.close.timer,c.g.d.conn,c.g.d.clock,c.g.d.base,c.g.d.close.returnPC⟩
def transition (c : Call) (s : RAMMachine) : Quic.ConnClose.RISCV64.EntryCall :=
  ⟨timer c s,c.g.d.codeWord,c.g.d.base⟩
def enter (c : Call) (s : RAMMachine) : Quic.ConnClose.RISCV64.State :=
  ⟨placement c,transition c s,s⟩

/-- Static addresses, permissions and loader grants. These depend only on
    the original arguments and installation, before executing the wrapper. -/
structure Installation (c : Call) : Prop where
  closeText : Text c.g.d c.g.d.close.base Quic.ConnClose.RISCV64.bytes.length
  timerText : Text c.g.d c.g.d.close.timer Quic.CloseTimer.RISCV64.bytes.length
  ptoText : Text c.g.d c.g.d.close.pto Quic.PTOPeriodUncapped.RISCV64.bytes.length
  source : Quic.ConnClose.Linked.LoadedCall c.g.d.close
    (fun a => mappedBytes (mapping c.g c.g.s) a 1)
  aliases : ∀ v, c.g.d.depth.Contains v ∨ c.g.d.d.b.ram.Contains v ∨ c.g.d.input.Contains v →
    ∀ u, c.g.physical v = c.g.physical u → v = u
  linear : ∀ v, (c.g.d.targetSlot.Contains v ∨ c.g.d.closeStack.Contains v) →
    v.toNat % 8 = 0 → ∀ i < 8, c.g.physical (atByte v i) = atByte (c.g.physical v) i
  protectedRegion : ∀ v, c.g.d.targetSlot.Contains v ∨ c.g.d.closeStack.Contains v →
    ¬ c.g.footprint (c.g.physical v).toNat
  front : ∀ s, stable c.g s → Quic.ConnClose.RISCV64.Boundary (placement c) (transition c s)
  placed : ∀ s, stable c.g s → Quic.CloseTimer.RISCV64.Boundary (placement c)
    (timer c (put s .PC c.g.d.close.timer))
  boundary : ∀ s, stable c.g s → ∀ m, Quic.ConnClose.RISCV64.FrontFrame (placement c) (transition c s) m →
    Quic.CloseTimer.RISCV64.Boundary (placement c) (timer c m)
  leaf : ∀ s, stable c.g s → ∀ m, Quic.ConnClose.RISCV64.FrontFrame (placement c) (transition c s) m →
    Nonempty (Quic.CloseTimer.RISCV64.LeafRAM (placement c) (timer c m))
  close_codeAlign : (transition c c.g.s).base.toNat % 4 = 0
  close_reasonError : (transition c c.g.s).reason ≠ (transition c c.g.s).timer.conn + errorOffset
  close_contiguous : ∀ a ∈ Quic.ConnClose.RISCV64.writeLocations (transition c c.g.s), ∀ j < 8,
    (placement c).physical (relativeAddress a j) = relativeAddress ((placement c).physical a) j
  close_readSeparate : ∀ a ∈ Quic.ConnClose.RISCV64.readLocations (transition c c.g.s), ∀ b ∈ Quic.ConnClose.RISCV64.writeLocations (transition c c.g.s), a ≠ b →
      ∀ i < 8, ¬ Quic.CloseTimer.RISCV64.owns (placement c) b 8 ((placement c).physical (relativeAddress a i)).toNat
  close_timerSeparate : ∀ a ∈ (transition c c.g.s).timer.clock :: (Quic.CloseTimer.RISCV64.keptInputs (transition c c.g.s).timer) ++
      Quic.CloseTimer.RISCV64.writeLocations (transition c c.g.s).timer,
    ∀ i < 8, ∀ b ∈ Quic.ConnClose.RISCV64.writeLocations (transition c c.g.s), ¬ Quic.CloseTimer.RISCV64.owns (placement c) b 8 ((placement c).physical (relativeAddress a i)).toNat
  timer_codeAlign : (timer c c.g.s).base.toNat % 4 = 0
  timer_ptoLow : 0x150 ≤ (timer c c.g.s).base.toNat
  timer_contiguous : ∀ a ∈ Quic.CloseTimer.RISCV64.writeLocations (timer c c.g.s), ∀ j < 8,
    (placement c).physical (relativeAddress a j) = relativeAddress ((placement c).physical a) j
  timer_separateWords : ∀ a ∈ Quic.CloseTimer.RISCV64.writeLocations (timer c c.g.s), ∀ b ∈ Quic.CloseTimer.RISCV64.writeLocations (timer c c.g.s) ++ Quic.CloseTimer.RISCV64.keptInputs (timer c c.g.s), a ≠ b →
    apart ((placement c).physical a) 8 ((placement c).physical b) 8
  timer_keptSeparate : ∀ a ∈ Quic.CloseTimer.RISCV64.keptInputs (timer c c.g.s), ∀ i < 8, ¬ Quic.CloseTimer.RISCV64.writes (placement c) (timer c c.g.s) ((placement c).physical (relativeAddress a i)).toNat
  timer_connStack : apart (timer c c.g.s).conn connectionSize (Quic.CloseTimer.RISCV64.frameBase (timer c c.g.s)) 48
  timer_clockStack : apart (timer c c.g.s).clock 8 (Quic.CloseTimer.RISCV64.frameBase (timer c c.g.s)) 48
  timer_ptoConn : apart (Quic.CloseTimer.RISCV64.ptoBase (timer c c.g.s)) Quic.PTOPeriodUncapped.RISCV64.bytes.length (timer c c.g.s).conn connectionSize
  timer_ptoStack : apart (Quic.CloseTimer.RISCV64.ptoBase (timer c c.g.s)) Quic.PTOPeriodUncapped.RISCV64.bytes.length (Quic.CloseTimer.RISCV64.frameBase (timer c c.g.s)) 48

structure Invocation where
  parent : Call
  node : Node parent.g.d
  installed : parent.g.d.active → Installation parent

end Quic.OnClose.RVBody
