import Proofs.QuicOnStreamWriteRISCV64Stage

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def allocCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 120, 4, []⟩]

theorem allocCall_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (allocCallLog a.b) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure AllocReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (original a) s
  active : Active a s
  slot : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset
  amount : wordAt (bytes a s) (a.b.request .linuxRV) = BitVec.ofNat 64 (16 + a.x.count)
  pc : s.regs.get? .PC = some a.b.alloc
  link : s.regs.get? .x1 = some (a.b.entry + 124)
  state : HasWord s 10 (a.b.state)
  request : HasWord s 11 (a.b.request .linuxRV)
  output : HasWord s 12 (a.b.output .linuxRV)

theorem enter_alloc (e : Loaded load a) (c : Control a (original a) s) (act : Active a s)
    (slot : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset) (amt : wordAt (bytes a s) (a.b.request .linuxRV) = BitVec.ofNat 64 (16 + a.x.count))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 120))
    (state : HasWord s 10 (a.b.state)) (request : HasWord s 11 (a.b.request .linuxRV))
    (output : HasWord s 12 (a.b.output .linuxRV)) :
    ∃ t, Runs a (allocCallLog a.b) s t ∧ AllocReady a t := by
  let t := callStep load.actualEntry 120 a.b.alloc s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-39944) rfl _ (alloc_target e) (alloc_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.event.callKeep (by decide)⟩,
    ⟨act.ptr.callKeep (by decide),act.count.callKeep (by decide)⟩,slot,amt,
    dest,link,state.callKeep (by decide),request.callKeep (by decide),output.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [allocCallLog,e.entry]
  exact run

theorem launch (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 108)) (live : Live a s) (word : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset) :
    ∃ t, Runs a (stageLog a.b ++ allocCallLog a.b) s t ∧ AllocReady a t := by
  obtain ⟨u,path,f,active,slot,amt,next,state,request,output⟩ := stage_request e c pc live word
  obtain ⟨t,call,ready⟩ := enter_alloc e f active slot amt next state request output
  exact ⟨t,path.append call,ready⟩

end Quic.OnStreamWrite.RISCV64
