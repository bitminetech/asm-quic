import Proofs.QuicOnLossTimerRISCV64SpaceSaved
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

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

structure Anchored (a : Invocation) (s : RAMMachine) : Prop where
  bank : Saved a (bytes a s)
  view : View a.b (bytes a s) (original a)
  state : HasWord s 22 (a.b.state)
  conn : HasWord s 9 (a.b.connection)

def Across (s t : RAMMachine) :=
  t.regs.get? .x18 = s.regs.get? .x18 ∧
  t.regs.get? .x19 = s.regs.get? .x19 ∧
  t.regs.get? .x20 = s.regs.get? .x20 ∧
  t.regs.get? .x21 = s.regs.get? .x21

def afterLookup (k : Lookup) := callOffset .linuxRV k.index + Quic.Put24.Contract.Profile.linuxRV.callLength

structure SpaceBack (a : Invocation) (k : Lookup) (x : Address) (s t : RAMMachine) : Prop where
  ready : Ready a t (afterLookup k)
  keeps : Across s t
  result : wordAt (bytes a t) (a.b.pnOutput .linuxRV) = Space.Registered.result x

theorem SpaceEvidence.back (ev : SpaceEvidence a k x s t) (e : Loaded load a)
    (h : SpaceStart a k x s) (c : Anchored a s) : SpaceBack a k x s t := by
  obtain ⟨f,bank,view,result⟩ := ev.restore e h c.bank c.view
  refine ⟨⟨⟨⟨?_,f.1⟩,?_,bank,f⟩,view,?_,?_⟩,?_,result⟩
  · rw [e.caller,← e.entry];exact ev.pc
  · exact (ev.keeps .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp
  · exact (ev.keeps .x22 (by decide) (by decide) (by decide) (by decide)).trans c.state
  · exact (ev.keeps .x9 (by decide) (by decide) (by decide) (by decide)).trans c.conn
  · refine ⟨?_,?_,?_,?_⟩ <;> exact ev.keeps _ (by decide) (by decide) (by decide) (by decide)

theorem SpaceStart.invoke (h : SpaceStart a k x s) (e : Loaded load a)
    (z : SpaceEnv a) (c : Anchored a s) :
    ∃ t, SpaceRun a (a.calls k.index) s (pnTrace a k) t ∧
      SpaceBack a k x s t ∧ (pnTrace a k).length ≤ 7 ∧
      Space.Registered.Footprint .linuxRV (pnKey a.b k) := by
  obtain ⟨es,t,run,ev,rflTrace,len,foot⟩ := h.evidence e z
  subst es
  exact ⟨t,run,ev.back e h c,len,foot⟩

end Quic.OnLossTimer.RISCV64
