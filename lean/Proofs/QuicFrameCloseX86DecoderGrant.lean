import Proofs.QuicFrameCloseX86Ready
import Proofs.QuicFrameCloseDecoderAccess
import Expected.QuicFrameCloseX86DecoderLease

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


open Quic.Lookup (Holds atByte)
open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)

theorem decoderFixed (e : Loaded load a) (h : DecoderReady a s) :
    Immutable os.profile a.b s.mem.read a.initial.mem.read := by
  intro v hv
  have safe := e.geometry.codeProtected hv
  exact h.held.frame v (fun hit => hit.elim safe.1 safe.2)

theorem decoderLoaded (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s) :
    V3.Loaded (decoderData e.located e.link e.incoming.1 e.geometry) s.mem.read (s.mem.readSize .q) := by
  have g := e.geometry
  have req : inside a.b.input a.b.request 8 := by simp [inside,Buffers.input]
  have stop : inside a.b.input (a.b.request+8) 8 :=
    inside_offset g.event (d := 8) (by change 8+8 ≤ 24; decide) (by decide)
  have firstFit := subvalid g.event req
  have stopFit := subvalid g.event stop
  have words := decoderWords g h.held.view e.input
  refine ⟨sourceHolds ?_,decoderText g (decoderFixed e h) d.bytes,?_,?_⟩

  · have text := (Framed.text e h.held.frame).wrapper
    cases os <;> exact text
  · exact (read_word _ _ firstFit).trans words.1
  · exact (read_word _ _ stopFit).trans words.2

def decoderInvocation (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s) :
    V3.X86_64.Call os where
  d := decoderData e.located e.link e.incoming.1 e.geometry
  s := s
  loaded := decoderLoaded e d h
  pc := h.pc
  live := h.held.live
  sp := by cases os <;> exact h.sp
  packet := h.packet
  bounds := h.bounds
  output := by cases os <;> change s.regs.rdx = frameBase a.b + 0 <;> rw [show frameBase a.b + 0 = frameBase a.b by bv_omega] <;> exact h.output
  link := by cases os <;> exact h.link

  direction := (congrArg Prod.fst h.held.ambient).trans e.direction
  canon := by
    intro r mem v hv
    have g := e.geometry
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (e.readable v (.inl hv)).2
    · exact (e.readable v (.inr (.inr (.inl (submem (headerInside a.b) hv))))).2
    · exact (e.writable v (.inr (submem (outputInside g) hv))).2
    · exact (e.readable v (.inr (.inr (.inr (.inr (submem (Geometry.inStack g.nested) hv)))))).2
    · exact (e.executable v ⟨a.b.decoderCode os.profile,by simp [Buffers.images],hv⟩).2
    · exact (e.executable v ⟨a.b.code os.profile,by simp [Buffers.images],submem (sourceInside g) hv⟩).2
  canonicalReturn := (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
    decoderResumeInside e.geometry⟩).2

end Quic.FrameClose.X86_64
