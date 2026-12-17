import Proofs.QuicOnOpenStreamRISCV64Locator

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure AssignReady (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  held : Held a m s
  staged : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset
  pc : s.regs.get? .PC = some a.b.assign
  link : s.regs.get? .x1 = some (a.b.entry + 90)
  state : HasWord s 10 (a.b.state)
  request : HasWord s 11 (a.b.locator .linuxRV)

def assignLog (p : Buffers) : List Event :=
  [⟨p.entry + 86, 4, []⟩]

theorem assign_scope (e : Loaded load a) : Scoped .linuxRV a.b (assignLog a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter_assign {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (staged : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 86))
    (state : HasWord s 10 (a.b.state)) (request : HasWord s 11 (a.b.locator .linuxRV)) :
    ∃ t, Runs a (assignLog a.b) s t ∧ AssignReady a m t := by
  let t := callStep load.actualEntry 86 a.b.assign s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-182) rfl _ (assign_target e) (assign_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.actions.callKeep (by decide),c.event.callKeep (by decide)⟩,
    staged,dest,link,state.callKeep (by decide),request.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [assignLog,e.located.entry]
  exact run

end Quic.OnOpenStream.RISCV64
