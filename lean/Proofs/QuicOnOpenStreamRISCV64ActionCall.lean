import Proofs.QuicOnOpenStreamRISCV64Notice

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

structure ActionReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (original a) s
  staged : Notice .linuxRV a.b (bytes a s)
  pc : s.regs.get? .PC = some a.b.action
  link : s.regs.get? .x1 = some (a.b.entry + 112)
  actions : HasWord s 10 (a.b.actions)
  request : HasWord s 11 (a.b.appendArg .linuxRV)
  output : HasWord s 12 (a.b.output .linuxRV)

def actionLog (p : Buffers) : List Event :=
  [⟨p.entry + 108, 4, []⟩]

theorem action_scope (e : Loaded load a) : Scoped .linuxRV a.b (actionLog a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter_action (e : Loaded load a) (c : Control a (original a) s)
    (staged : Notice .linuxRV a.b (bytes a s))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 108))
    (actions : HasWord s 10 (a.b.actions)) (request : HasWord s 11 (a.b.appendArg .linuxRV)) (output : HasWord s 12 (a.b.output .linuxRV)) :
    ∃ t, Runs a (actionLog a.b) s t ∧ ActionReady a t := by
  let t := callStep load.actualEntry 108 a.b.action s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-38940) rfl _ (action_target e) (action_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.actions.callKeep (by decide),c.event.callKeep (by decide)⟩,
    staged,dest,link,actions.callKeep (by decide),request.callKeep (by decide),output.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [actionLog,e.located.entry]
  exact run

end Quic.OnOpenStream.RISCV64
