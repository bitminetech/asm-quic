import Proofs.QuicFrameCloseRISCV64TimerSeparate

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


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

open Quic.ConnDrain.RISCV64 (timerAt)
open Quic.CloseTimer.RISCV64 (Placement)

theorem returnAligned (e : Loaded load a) :
    Sail.BitVec.access (a.b.drainRet .linuxRV) 0 = 0#1 := by
  change Sail.BitVec.access (address a.b.entry 86) 0 = 0#1
  rw [e.located.entry]
  exact address_aligned e _ (by decide)

theorem timerEntry (e : Loaded load a) (d : DrainLease a) (h : DrainReady a s) :
    Quic.CloseTimer.RISCV64.Entry (drainState a s).placement
      (timerAt (drainState a s).call (put s .PC a.b.timer)) := by
  have g := e.geometry
  have low : 0x150 ≤ a.b.timer.toNat := by
    rw [e.located.timer,ConnDrain.Linked.Load.timer,a.calls.drain.fixedELF (by decide)]
    decide +kernel
  have frame : Quic.CloseTimer.RISCV64.frameBase
      (timerAt (drainState a s).call (put s .PC a.b.timer)) = a.b.stackBase .linuxRV :=
    childBase a.b .linuxRV
  have period : Quic.CloseTimer.RISCV64.ptoBase
      (timerAt (drainState a s).call (put s .PC a.b.timer)) = a.b.period := periodAddress e
  refine ⟨read_put s .PC _,?_,?_,?_,?_,g.child_aligned,g.childLow,returnAligned e,
    e.aligned _ (timerRegion a),timerExtent e,low,g.stateExtent,g.clockExtent,
    ?_,?_,?_,?_,g.stateClock,?_,?_,?_,d.timer s h.held.frame.1.platform⟩
  · exact (read_put_other s .PC .x10 a.b.timer (by decide)).trans h.conn
  · exact (read_put_other s .PC .x11 a.b.timer (by decide)).trans h.time
  · exact (read_put_other s .PC .x2 a.b.timer (by decide)).trans (drainStack h)
  · exact (read_put_other s .PC .x1 a.b.timer (by decide)).trans h.link
  · exact fun _ hw => e.writeLinear _ _ (timerWrite e s hw)
  · exact fun _ hw _ hy => timerSeparated e d s hw hy
  · exact fun _ hx => keptSafe e s hx
  · rw [frame];exact g.stateChild
  · rw [frame];exact g.clockChild
  · rw [period];exact g.codeState (periodRegion a) (periodSize a)
  · rw [period,frame];exact g.codeChild (periodRegion a) (periodSize a)

theorem drainEntry (e : Loaded load a) (d : DrainLease a) (h : DrainReady a s) :
    Quic.ConnDrain.RISCV64.EntryAt a.calls.drain (drainState a s) := by
  have g := e.geometry
  have f := h.held.frame.1.platform
  have base : (drainState a s).call.base = a.b.drain := timerAddress e
  have source : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hv : (a.b.code .linuxRV).Contains (a.b.entry + BitVec.ofNat 64 i) := g.site hi
    have eq := f.ram _ (e.protectedCode _ (.inl ⟨_,by simp [Buffers.images],hv⟩))
    rw [← e.wrapper i hi]
    unfold mappedRead
    rw [eq]
  refine ⟨rfl,?_,⟨timerEntry e d h,d.clock s f,d.period s f⟩,base.trans e.located.drain,
    e.located.resume,drainBinding e.located e.link e.incoming.1 source⟩
  refine ⟨?_,h.conn,h.time,h.errorPtr,drainStack h,h.link,returnAligned e,?_,?_,
    g.stateAlign,g.clockAlign,(peerCell g).aligned,g.peerExtent,g.stateExtent,g.clockExtent,
    ?_,?_,?_,d.drain s f⟩
  · rw [base]; exact h.pc
  · rw [base]; exact drain_aligned e
  · rw [base]; exact drainExtent e
  · exact fun _ hw => e.writeLinear _ _ (drainWrite e s hw)
  · intro v hv w hw ne i hi
    have ok := drainWrite e s hw
    exact physicalAway e s ok (alignedWords (drainRead e s hv) ok.2.1 ne) i hi
  · intro v hv i hi w hw
    exact physicalAway e s (drainWrite e s hw) (timerDistinct e s hv hw) i hi

end Quic.FrameClose.RISCV64
