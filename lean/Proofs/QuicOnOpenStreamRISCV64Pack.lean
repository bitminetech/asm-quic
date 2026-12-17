import Proofs.QuicOnOpenStreamRISCV64Launch
import Proofs.QuicOnOpenStreamBorrow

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

open Quic.StreamFree.Registered (subinside)

def createBuffers (a : Invocation) (s : RAMMachine) : StreamNew.Registered.Buffers :=
  ⟨a.calls.create.actualEntry,a.calls.nested.alloc.actualEntry,a.calls.nested.conn.actualEntry,
    a.calls.nested.index.actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.b.extent⟩

theorem realize (e : Loaded load a) (c : CreationReady a s) :
    createBuffers a s = a.b.newBuffers .linuxRV := by
  unfold createBuffers
  rw [← e.located.create,← e.located.alloc,← e.located.connIndex,← e.located.streamIndex]
  have r10 : s.regs.get? .x10 = some (a.b.state) := c.state
  have r11 : s.regs.get? .x11 = some (a.b.request .linuxRV) := c.request
  have r2 : s.regs.get? .x2 = some (frameBase a.b) := c.held.sp
  have r1 : s.regs.get? .x1 = some (a.b.entry + 76) := c.link
  simp only [reg,r10,r11,r2,r1,Option.getD_some]
  have sp : frameBase a.b = a.b.childSP .linuxRV := by
    change frameBase a.b = frameBase a.b - 0
    bv_omega
  rw [sp]
  rfl

def child (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    Quic.StreamNew.RISCV64.Invocation :=
  ⟨s,a.calls.create,a.calls.nested,a.b.extent,a.physical,a.footprint,
    adapt (realize e k) (resources (k.held.view.transfer e.geometry e.input) active k.staged)⟩

theorem child_buffers (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    Quic.StreamNew.RISCV64.buffers (child e k active) = a.b.newBuffers .linuxRV := realize e k

theorem child_layout (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    (child e k active).input.layout = a.x.layout :=
  adapt_layout (realize e k) (resources (k.held.view.transfer e.geometry e.input) active k.staged)

theorem create_regs (e : Loaded load a) (k : CreationReady a s) :
    ∀ r ∈ [Register.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
      (s.regs.get? r).isSome := by
  have stay (r : Register) (mem : r ∈ [.x8,.x20,.x22,.x23,.x24,.x25,.x26,.x27]) :
      (s.regs.get? r).isSome := by
    rw [← k.held.frame.1.regs r (by
      simp at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister])]
    apply e.registers
    simp at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  intro r hr
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have known := k.held.sp
    simpa [HasWord,xreg,word] using congrArg Option.isSome (show s.regs.get? .x2 = some _ from known)
  · exact stay _ (by decide)
  · have known := k.nine
    simpa [HasWord,xreg,word] using congrArg Option.isSome (show s.regs.get? .x9 = some _ from known)
  · have known := k.state
    simpa [HasWord,xreg,word] using congrArg Option.isSome (show s.regs.get? .x10 = some _ from known)
  · have known := k.request
    simpa [HasWord,xreg,word] using congrArg Option.isSome (show s.regs.get? .x11 = some _ from known)
  · have known := k.held.state
    simpa [HasWord,xreg,word] using congrArg Option.isSome (show s.regs.get? .x18 = some _ from known)
  · have known := k.held.actions
    simpa [HasWord,xreg,word] using congrArg Option.isSome (show s.regs.get? .x19 = some _ from known)
  · exact stay _ (by decide)
  · have known := k.held.event
    simpa [HasWord,xreg,word] using congrArg Option.isSome (show s.regs.get? .x21 = some _ from known)
  · exact stay _ (by decide)
  · exact stay _ (by decide)
  · exact stay _ (by decide)
  · exact stay _ (by decide)
  · exact stay _ (by decide)
  · exact stay _ (by decide)

end Quic.OnOpenStream.RISCV64
