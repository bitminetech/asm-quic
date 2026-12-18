import Proofs.QuicFrameCloseX86TimerEntry

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem drainEntry (e : Loaded load a) (d : DrainLease a) (h : DrainReady a s) :
    Quic.ConnDrain.X86_64.EntryAt a.calls.drain (drainState a s) := by
  have g := e.geometry
  have timer := timerEntry e d h
  have source := drainBinding e.located e.link e.incoming.1 (read := s.mem.read) (by have text := (Framed.text e h.held.frame).wrapper; cases os <;> exact text)
  have code := (d.text s.mem (drainFixed e h)).1
  have stack := drainStack h
  have peer := g.peerChild
  rw [show os.profile.stack = 8 by cases os <;> rfl] at peer
  refine ⟨?_,drainReturn (s := s) e h,source⟩
  change Quic.ConnDrain.X86_64.Entry (Quic.ConnDrain.X86_64.short (timerProfile os.profile)) _ s a.readable a.writable a.executable
  rw [← e.located.drain]
  refine ⟨code,h.pc,?_,drainExtent e,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [h.conn,h.time,h.errorPtr,Quic.CloseTimer.X86_64.stackBase,stack,childBase,timerAddress e]
  · exact timer
  · exact fun i hi => (codeAccess e (drainRegion a) (drainSize a) i hi).1
  · exact fun i hi => (codeAccess e (drainRegion a) (drainSize a) i hi).2
  · exact g.codeState (drainRegion a) (drainSize a)
  · exact g.peerExtent
  · exact g.peerState
  · exact g.peerClock
  · exact peer
  · exact g.stateAlign
  · exact g.clockAlign
  · exact (peerCell g).aligned
  · exact (errorAccess e).1
  · exact (errorAccess e).2
  · intro off hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact (connAccess e 8 (by decide)).1
    · exact (connAccess e 72 (by decide)).1
  · intro off hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact (connAccess e 8 (by decide)).2
    · exact (connAccess e 72 (by decide)).2
    · exact (connAccess e 80 (by decide)).2

end Quic.FrameClose.X86_64
