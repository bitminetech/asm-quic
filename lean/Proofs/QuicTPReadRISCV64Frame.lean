import Expected.QuicTPReadRISCV64Platform
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicTPReadRISCV64Fetch

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev buffers (a : Invocation) := a.b

def duringCall (r : Register) :=
  volatileReg r ∨
    r ∈ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

/-- Keep the saved connection and loop registers available across child calls. -/
def Present (a : Invocation) (s : RAMMachine) : Prop :=
  ∀ r ∈ [Register.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24], (a.initial.regs.get? r).isSome → (s.regs.get? r).isSome

theorem Present.transport {a : Invocation} {s t : RAMMachine} (prior : Present a s)
    (kept : ∀ r ∈ [Register.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24], s.regs.get? r = t.regs.get? r) : Present a t := by
  intro r hr start
  rw [← kept r hr]
  exact prior r hr start

structure CallFrame (a : Invocation) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ duringCall r → a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s
  present : Present a s

theorem CallFrame.platform {a : Invocation} {s : RAMMachine}
    (f : CallFrame a s) : PlatformFrame a s := by
  refine ⟨fun r hr => f.regs r ?_,f.ram,f.retains⟩
  intro bad
  apply hr
  rcases bad with tmp|tmp
  · exact .inl tmp
  right
  simp at tmp
  rcases tmp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Loaded.alignment {load : Load .linuxRV} {a : Invocation}
    (e : Loaded load a) : load.actualEntry.toNat % 4 = 0 := by
  rw [← e.located.entry]
  exact e.aligned

theorem CallFrame.start (a : Invocation) : CallFrame a a.initial :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, .refl _,fun _ _ h => h⟩

variable {a : Invocation} {s t : RAMMachine}

theorem CallFrame.trans (f : CallFrame a s) (h : ResidentFrame a.footprint s t) :
    CallFrame a t :=
  ⟨fun r hr => (f.regs r hr).trans (h.1 r fun h => hr (.inl (.inl h))),
    fun i hi => (f.ram i hi).trans (h.2 i hi), fun i hi => h.retains i (f.retains i hi),
    f.present.transport (by
      intro r hr
      apply h.regs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ScratchRegister])⟩

theorem CallFrame.update (f : CallFrame a s) (r : Register) (v : RegisterType r)
    (ok : duringCall r ∨ a.initial.regs.get? r = some v) :
    CallFrame a (put s r v) := by
  have live : Present a (put s r v) := by
    intro q hq start
    by_cases same : q = r
    · subst q
      rw [read_put]
      rfl
    · rw [read_put_other _ _ _ _ same]
      exact f.present q hq start
  refine ⟨?_, f.ram, f.retains, live⟩
  intro q hq
  by_cases same : q = r
  · subst q
    rw [read_put]
    exact ok.resolve_left hq
  · rw [read_put_other _ _ _ _ same]
    exact f.regs q hq

theorem CallFrame.pc (f : CallFrame a s) (v : Address) : CallFrame a (put s .PC v) :=
  f.update _ _ (.inl (by simp [duringCall, volatileReg, ScratchRegister]))

theorem CallFrame.next (f : CallFrame a s) (v : Address) : CallFrame a (put s .nextPC v) :=
  f.update _ _ (.inl (by simp [duringCall, volatileReg, ScratchRegister]))

end Quic.TPRead.RISCV64
