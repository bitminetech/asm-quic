import Proofs.QuicFrameCloseRISCV64Peer
import Proofs.QuicFrameClosePeerSlot
noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


structure DrainReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (marked a.b (original a)) s
  pc : s.regs.get? .PC = some a.b.drain
  link : s.regs.get? .x1 = some (a.b.entry + 86)
  conn : HasWord s 10 (a.b.state)
  time : HasWord s 11 (a.b.now)
  errorPtr : HasWord s 12 (a.b.peer .linuxRV)

def drainLog (p : Buffers) : List Event :=
  [⟨p.entry + 82, 4, []⟩]

theorem enter_drain (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 82))
    (state : HasWord s 10 (a.b.state)) (handle : HasWord s 11 (a.b.now))
    (output : HasWord s 12 (a.b.peer .linuxRV)) :
    ∃ t, Runs a (drainLog a.b) s t ∧ DrainReady a t ∧
      wordAt (bytes a t) (a.b.peer .linuxRV) = wordAt (bytes a s) (a.b.peer .linuxRV) := by
  let t := callStep load.actualEntry 82 a.b.drain s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-17714) rfl _ (drain_target e) (drain_aligned e)
  refine ⟨t,?_,⟨⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.now.callKeep (by decide),c.request.callKeep (by decide)⟩,
    dest,link,state.callKeep (by decide),handle.callKeep (by decide),output.callKeep (by decide)⟩,rfl⟩
  simp only [observe,e.width] at run
  rw [drainLog,e.located.entry]
  exact run

def acceptLog (b : Buffers) := markLog b ++ peerLog b ++ drainLog b

theorem to_drain (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 58)) :
    ∃ t, Runs a (acceptLog a.b) s t ∧ DrainReady a t ∧
      wordAt (bytes a t) (a.b.peer .linuxRV) = wordAt (bytes a s) (a.b.peer .linuxRV) := by
  obtain ⟨u,w,held,next,stack⟩ := mark e c pc
  obtain ⟨v,r,control,same,dest,conn,clock,ptr⟩ := peer e held next
  obtain ⟨t,call,ready,preserve⟩ := enter_drain e control dest conn clock ptr
  refine ⟨t,(w.append r).append call,ready,?_⟩
  rw [preserve,same]
  exact stack _ (peerCell e.geometry).read

end Quic.FrameClose.RISCV64
