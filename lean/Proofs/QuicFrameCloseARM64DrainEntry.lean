import Proofs.QuicFrameCloseARM64TimerEntry

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem drainEntry (e : Loaded load a) (d : DrainLease a) (h : DrainReady a s) :
    Quic.ConnDrain.ARM64.EntryAt a.calls.drain s := by
  have g := e.geometry
  have timer := timerEntry e d h
  have source := drainBinding e.located e.link e.incoming.1 (Framed.text e h.held.frame).linked
  have code := (d.text s.mem (drainFixed e h) (MemoryFrame.perm h.held.frame)).1
  have stack := drainStack h
  have peer := g.peerChild
  rw [show os.profile.stack = 0 by cases os <;> rfl] at peer
  refine ⟨?_,drainReturn (s := s) e h,source⟩
  rw [← e.located.drain]
  have ptr : Quic.PTOPeriodUncapped.ARM64.ptr s 0 = a.b.state := h.conn
  have now : Quic.PTOPeriodUncapped.ARM64.ptr s 1 = a.b.now := h.time
  have err : Quic.PTOPeriodUncapped.ARM64.ptr s 2 = a.b.peer os.profile := h.errorPtr
  refine ⟨code,h.pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [ptr,now,err,Quic.CloseTimer.ARM64.stackBase,stack,childBase,timerAddress e]
  · exact timer
  · exact g.peerExtent
  · exact g.peerState
  · exact g.peerClock
  · exact peer
  · exact g.stateAlign
  · exact g.clockAlign
  · exact (peerCell g).aligned
  · exact g.codeState (drainRegion a) (drainSize a)
  · exact readConn e h 8 (by decide)
  · exact readConn e h 72 (by decide)
  · exact Framed.read e h.held.frame _ 8 (.inr (.inr (peerCell g).read))
  · exact writeConn e h 8 (by decide)
  · exact writeConn e h 80 (by decide)
  · exact writeConn e h 72 (by decide)

end Quic.FrameClose.ARM64
