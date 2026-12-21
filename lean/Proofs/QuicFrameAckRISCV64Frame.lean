import Proofs.RISCV64RegisterPresence
import Expected.QuicFrameAckRISCV64Platform
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicFrameAckRISCV64Fetch

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameAck.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev buffers (a : Invocation) := a.b

def duringCall (r : Register) :=
  volatileReg r ∨
    r ∈ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

structure CallFrame (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  regs : ∀ r, ¬ duringCall r → a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s
  present : ∀ r ∈ [.x12,.x13,.x14,.x15,.x16,.x17,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
    (origin.regs.get? r).isSome → (s.regs.get? r).isSome

variable {origin : RAMMachine}

theorem CallFrame.platform {a : Invocation} {s : RAMMachine}
    (f : CallFrame a s origin) : PlatformFrame a s := by
  refine ⟨fun r hr => f.regs r ?_,f.ram,f.retains⟩
  intro bad
  apply hr
  rcases bad with tmp|tmp
  · exact .inl tmp
  right
  simp at tmp
  rcases tmp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Loaded.alignment {load : Load .linuxRV} {a : Invocation}
    (e : Loaded load a) : load.actualEntry.toNat % 4 = 0 := by
  rw [← e.located.entry]
  exact e.aligned

theorem CallFrame.start (a : Invocation) : CallFrame a a.initial :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, .refl _,fun _ _ h => h⟩

variable {a : Invocation} {s t : RAMMachine}

theorem CallFrame.trans (f : CallFrame a s origin) (h : ResidentFrame a.footprint s t)
    (kept : RetainsRegs s t) :
    CallFrame a t origin :=
  ⟨fun r hr => (f.regs r hr).trans (h.1 r fun h => hr (.inl (.inl h))),
    fun i hi => (f.ram i hi).trans (h.2 i hi), fun i hi => h.retains i (f.retains i hi),
    fun r saved hr => kept r (f.present r saved hr)⟩

theorem CallFrame.update (f : CallFrame a s origin) (r : Register) (v : RegisterType r)
    (ok : duringCall r ∨ a.initial.regs.get? r = some v) :
    CallFrame a (put s r v) origin := by
  refine ⟨?_, f.ram, f.retains, fun q saved live =>
    ((RetainsRegs.refl s).set r v) q (f.present q saved live)⟩
  intro q hq
  by_cases same : q = r
  · subst q
    rw [read_put]
    exact ok.resolve_left hq
  · rw [read_put_other _ _ _ _ same]
    exact f.regs q hq

theorem CallFrame.pc (f : CallFrame a s origin) (v : Address) : CallFrame a (put s .PC v) origin :=
  f.update _ _ (.inl (by simp [duringCall, volatileReg, ScratchRegister]))

theorem CallFrame.next (f : CallFrame a s origin) (v : Address) : CallFrame a (put s .nextPC v) origin :=
  f.update _ _ (.inl (by simp [duringCall, volatileReg, ScratchRegister]))

end Quic.FrameAck.RISCV64
