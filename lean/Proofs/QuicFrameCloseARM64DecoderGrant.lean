import Proofs.QuicFrameCloseARM64Ready
import Proofs.QuicFrameCloseDecoderAccess
import Expected.QuicFrameCloseARM64DecoderLease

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


open Quic.Lookup (Holds atByte)
open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)

theorem decoderFixed (e : Loaded load a) (h : DecoderReady a s) :
    Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 := by
  intro v hv
  have safe := e.geometry.codeProtected hv
  exact MemoryFrame.outside h.held.frame v (fun hit => hit.elim safe.1 safe.2)

theorem decoderLoaded (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s) :
    V3.Loaded (decoderData e.located e.link e.incoming.1 e.geometry) s.mem.read8 s.mem.read64 := by
  have g := e.geometry
  have req : inside a.b.input a.b.request 8 := by simp [inside,Buffers.input]
  have stop : inside a.b.input (a.b.request+8) 8 :=
    inside_offset g.event (d := 8) (by change 8+8 ≤ 24; decide) (by decide)
  have firstFit := subvalid g.event req
  have stopFit := subvalid g.event stop
  have words := decoderWords g h.held.view e.input
  refine ⟨sourceHolds ?_,decoderText g (decoderFixed e h) d.bytes,?_,?_⟩

  · have text := (Framed.text e h.held.frame).linked
    exact text
  · exact (read_word _ _ firstFit).trans words.1
  · exact (read_word _ _ stopFit).trans words.2

def decoderInvocation (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s) :
    V3.ARM64.Call os where
  d := decoderData e.located e.link e.incoming.1 e.geometry
  s := s
  loaded := decoderLoaded e d h
  pc := h.pc
  live := h.held.live
  sp := by cases os <;> change s.sp = frameBase a.b - 0 <;> rw [show frameBase a.b - 0 = frameBase a.b by bv_omega] <;> exact h.held.sp
  packet := h.packet
  bounds := h.bounds
  output := by cases os <;> exact h.output
  link := by cases os <;> exact h.link

  code := d.image s.mem (decoderFixed e h) (MemoryFrame.perm h.held.frame)
  read := by
    intro v n ok
    rcases decoderAccess e.geometry ok with ⟨rfl,wire⟩|⟨rfl,_,r⟩|⟨_,rfl,r⟩
    · exact MemoryFrame.readable h.held.frame _ _ (d.wire v wire)
    · exact Framed.read e h.held.frame v _ (.inl r)
    · exact Framed.read e h.held.frame v _ (.inr (.inr r))
  write := by
    intro v n ok
    obtain ⟨rfl,cell,_⟩ := decoderSlot e.geometry ok
    exact Framed.write e h.held.frame v _ (.inr cell.write)

end Quic.FrameClose.ARM64
