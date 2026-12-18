import Proofs.QuicFrameCloseRISCV64Ready
import Proofs.QuicFrameCloseDecoderAccess
import Expected.QuicFrameCloseRISCV64DecoderLease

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


open Quic.Lookup (Holds atByte)
open Quic.StreamFree.Registered (subinside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)


open Quic.RISCV64.WordRAM

def decoderGuest (e : Loaded load a) (s : RAMMachine) : V3.RVBody.Guest :=
  ⟨decoderData e.located e.link e.incoming.1 e.geometry,s,a.physical,a.footprint⟩

theorem decoderFixed (e : Loaded load a) (h : DecoderReady a s) :
    Immutable .linuxRV a.b (mappedRead a.physical s) (mappedRead a.physical a.initial) := by
  intro v hv
  have same := h.held.frame.1.ram _ (e.protectedCode v (.inl hv))
  unfold mappedRead
  rw [same]

theorem decoderPreserved (e : Loaded load a) (h : DecoderReady a s)
    {u : RAMMachine} (q : V3.RVBody.stable (decoderGuest e s) u) : Preserved a u := by
  have base := h.held.frame.1.platform
  refine ⟨fun r no => (base.regs r no).trans (q.1 r ?_),
    fun i hi => (base.ram i hi).trans (q.2 i hi)⟩
  intro yes
  simp only [V3.RVBody.scratch,List.mem_cons,List.not_mem_nil,or_false] at yes
  rcases yes with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact no (by simp [platformReg,volatileReg,ScratchRegister])

theorem decoderLoaded (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s) :
    V3.Loaded (decoderData e.located e.link e.incoming.1 e.geometry) (mappedRead a.physical s) (fun v => mappedBytes (mapping a s) v 8) := by
  have g := e.geometry
  have req : inside a.b.input a.b.request 8 := by simp [inside,Buffers.input]
  have stop : inside a.b.input (a.b.request+8) 8 :=
    inside_offset g.event (d := 8) (by change 8+8 ≤ 24; decide) (by decide)
  have firstFit := subvalid g.event req
  have stopFit := subvalid g.event stop
  have words := decoderWords g h.held.view e.input
  refine ⟨sourceHolds ?_,decoderText g (decoderFixed e h) d.bytes,?_,?_⟩
  · intro i hi
    have hv : (a.b.code .linuxRV).Contains (a.b.entry + BitVec.ofNat 64 i) :=
      g.site hi
    exact (decoderFixed e h _ ⟨_,by simp [Buffers.images],hv⟩).trans (e.wrapper i hi)
  · exact (mappedWord (a := a) (s := s) firstFit rfl).trans words.1
  · exact (mappedWord (a := a) (s := s) stopFit rfl).trans words.2

theorem decoderWrite (g : Geometry .linuxRV a.b) {v : Address}
    (ok : V3.CanWrite (a.b.args .linuxRV) v 8) :
    canWrite a.b v 8 ∧ inside (a.b.scratch .linuxRV) v 8 := by
  have cell := (decoderSlot g ok).2.1
  exact ⟨⟨.inr (.inr rfl),cell.aligned,.inr cell.write⟩,cell.write⟩

def decoderInvocation (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s) :
    V3.RVBody.Call where
  g := decoderGuest e s
  grants := by
    have g := e.geometry
    refine ⟨h.pc,h.link,?_,h.packet,h.bounds,h.output,decoderLoaded e d h,
      fun u q => d.controls u (decoderPreserved e h q),
      fun u q => e.translation u (decoderPreserved e h q).1,?_,
      fun u q => d.fetch u (decoderPreserved e h q),?_,?_,?_,?_,?_⟩
    · change s.regs.get? .x2 = some (frameBase a.b - 0)
      rw [show frameBase a.b - 0 = frameBase a.b by bv_omega]; exact h.held.sp
    · intro r mem v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact d.packet v hv
      · exact e.protectedCode v (.inr (submem (headerInside a.b) hv))
      · exact e.protectedCode v (.inl ⟨a.b.decoderCode .linuxRV,by simp [Buffers.images],hv⟩)
      · exact e.protectedCode v (.inl ⟨a.b.code .linuxRV,by simp [Buffers.images],submem (sourceInside g) hv⟩)
    · intro v ok q i hi
      exact e.writeInjective v q 8 (decoderWrite (a := a) g ok).1 i hi
    · intro v ok i hi
      exact e.writeLinear v 8 (decoderWrite (a := a) g ok).1 i hi
    · intro v ok i hi
      exact e.writesApart v 8 (decoderWrite (a := a) g ok).1 i hi
    · intro u q v n ok
      apply d.read u (decoderPreserved e h q) v n
      rcases decoderAccess g ok with hw|hb|hs
      · exact .inl hw
      · exact .inr hb
      · exact False.elim ((by decide : Quic.Put24.Contract.Profile.linuxRV.stack ≠ 8) hs.1)
    · intro u q v ok
      exact d.store u (decoderPreserved e h q) v (decoderWrite (a := a) g ok).1
        (decoderWrite (a := a) g ok).2

end Quic.FrameClose.RISCV64
