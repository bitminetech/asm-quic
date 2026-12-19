import Proofs.QuicOnLossTimerRISCV64DetectCall
import Proofs.QuicOnLossTimerDetectorReach
import Proofs.QuicOnLossTimerWords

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

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {b : DetectLoss.Machine.RISCV64.Invocation}

theorem DetectContext.platform (ctx : DetectContext a s b) (h : DetectStable a s)
    (fr : DetectLoss.Machine.RISCV64.CallFrame b t) : PlatformFrame a t := by
  have keep : ∀ j, ¬ platformReg j → ¬ DetectLoss.Machine.RISCV64.volatileReg j := by
    intro j unused used
    apply unused
    simp only [DetectLoss.Machine.RISCV64.volatileReg,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [platformReg,volatileReg,ScratchRegister]
  refine ⟨fun j no => (h.regs j no).trans ?_,fun i hi => (h.ram i hi).trans ?_,?_⟩
  · rw [← ctx.initial];exact fr.regs j (keep j no)
  · rw [← ctx.initial];exact fr.ram i (ctx.footprint.symm ▸ hi)
  · intro i hi
    apply fr.retains
    rw [ctx.initial]
    exact h.retains i hi

theorem DetectContext.read (ctx : DetectContext a s b) (g : Geometry .linuxRV a.b)
    {v n} (scope : DetectLoss.Machine.RISCV64.canRead (DetectLoss.Machine.RISCV64.buffers b) v n) : canRead a.b v n := by
  rw [ctx.storage] at scope
  exact ⟨scope.1,scope.2.1,g.detectReadLease scope.2.2⟩

theorem DetectContext.write (ctx : DetectContext a s b) (g : Geometry .linuxRV a.b)
    {v n} (scope : DetectLoss.Machine.RISCV64.canWrite (DetectLoss.Machine.RISCV64.buffers b) v n) : canWrite a.b v n := by
  rw [ctx.storage] at scope
  exact ⟨scope.1,scope.2.1,g.detectWriteLease scope.2.2⟩

theorem DetectStart.known (h : DetectStart a q s) (e : Loaded load a) (env : DetectEnv a) :
    ∀ r ∈ [Register.x2,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
      (s.regs.get? r).isSome := by
  intro r hr
  by_cases test : r = .x10
  · subst r;rw [h.conn];rfl
  have notPC : r ≠ .PC := by intro eq;subst r;contradiction
  have notNext : r ≠ .nextPC := by intro eq;subst r;contradiction
  apply h.carried _ notPC notNext test
  by_cases extra : r ∈ [Register.x16,.x17]
  · exact env.scratch r extra
  apply e.registers
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | exact (extra (by decide)).elim

theorem DetectStart.loaded (h : DetectStart a q s) (e : Loaded load a) (env : DetectEnv a)
    (ctx : DetectContext a s b) : DetectLoss.Machine.RISCV64.Loaded (a.calls 1) b := by
  have g := e.geometry
  have incoming := env.incoming s h.stable
  have wrapper := env.wrapper s h.stable
  have pc := detect_entry e
  have ret := detect_return e
  have known := h.known e env
  have mm (w : RAMMachine) : DetectLoss.Machine.RISCV64.mapping b w = mapping a w := by
    unfold DetectLoss.Machine.RISCV64.mapping mapping
    rw [ctx.physical]
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,h.pc,pc]
  · rw [ctx.initial,h.link,← ret];rfl
  · rw [ctx.initial]
    intro j hj
    apply known
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [ctx.storage,ctx.initial,ctx.physical];exact incoming
  · rw [ctx.storage];exact g.detectLayout env.layout
  · rw [ctx.storage];exact g.child_aligned
  · rw [(a.calls 1).entryIdentity,(e.link 1).1,(a.calls 1).elfFixed (.inr (.inr rfl))];rfl
  · rw [← ret]
    change Sail.BitVec.access (address a.b.entry 92) 0 = 0#1
    rw [e.located.entry];exact address_aligned e _ (by decide)
  · rw [ctx.initial,ctx.physical];exact wrapper
  · rw [ctx.storage,ctx.footprint,ctx.physical];exact env.protectedText
  · exact fun t f => (e.live t (ctx.platform h.stable f)).2.2.2
  · exact fun t f => e.translation t (ctx.platform h.stable f).regs
  · intro t f off site
    rw [mm]
    exact env.fetch _ (ctx.platform h.stable f) off site
  · rw [ctx.physical]
    exact fun v q n scope => e.writeInjective v q n (ctx.write g scope)
  · rw [ctx.physical]
    exact fun v n scope => e.writeLinear v n (ctx.write g scope)
  · rw [ctx.physical,ctx.footprint]
    exact fun v n scope => e.writesApart v n (ctx.write g scope)
  · intro t f v n scope
    rw [mm,ctx.physical]
    exact e.reads t (ctx.platform h.stable f) v n (ctx.read g scope)
  · rw [ctx.physical]
    exact fun t f v n scope => e.stores t (ctx.platform h.stable f) v n (ctx.write g scope)

end Quic.OnLossTimer.RISCV64
