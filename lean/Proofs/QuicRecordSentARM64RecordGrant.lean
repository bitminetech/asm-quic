import Proofs.QuicRecordSentARM64Ready
import Proofs.QuicRecordSentRecordLink

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subinside)


theorem RecordReady.out (h : RecordReady a s) : reg s 2 = a.b.locator os.profile := by
  rw [h.output]
  cases os <;> rfl

theorem RecordReady.stack (h : RecordReady a s) : s.sp = a.b.childSP os.profile := by
  rw [h.held.sp,frame_eq _ os,Buffers.childSP]
  cases os <;> simp [Quic.RecordAt.ARM64.OS.profile,Profile.stack]

theorem recordWords (e : Loaded load a) (h : RecordReady a s) :
    Quic.RecordAt.ARM64.inputWords s = lookupInput a.x := by
  change Quic.RecordAt.Registered.Input.mk (s.mem.read64 (reg s 0 + 2192)) (s.mem.read64 (reg s 0 + 2200))
    (s.mem.read64 (reg s 0 + 2208)) (s.mem.read64 (reg s 1)) = _
  rw [h.connection,h.index]

  have g := e.geometry
  obtain ⟨b,c,d,i⟩ := e.input.ringWords g h.held.view
  rw [read_word _ (a.b.conn a.x + 2192)
    ((e.input.connField g (d := 2192) (by decide) (by decide)).fit g),b]
  rw [read_word _ (a.b.conn a.x + 2200)
    ((e.input.connField g (d := 2200) (by decide) (by decide)).fit g),c]
  rw [read_word _ (a.b.conn a.x + 2208)
    ((e.input.connField g (d := 2208) (by decide) (by decide)).fit g),d]
  rw [read_word _ (a.b.conn a.x + 2216)
    ((e.input.connField g (d := 2216) (by decide) (by decide)).fit g),i]

theorem recordRegion (b : Buffers) (os : OS) :
    b.recordCode os.profile = ⟨b.record,48⟩ := by cases os <;> rfl

theorem recordSeparation (g : Geometry os.profile a.b) :
    (Region.mk (a.b.locator os.profile) 8).Disjoint ⟨a.b.record,48⟩ := by
  rw [← recordRegion _ os]
  exact g.resultText (by simp [Buffers.images])

theorem recordBound (g : Geometry os.profile a.b) :
    (Region.mk a.b.record 48).Valid := by
  rw [← recordRegion _ os]
  exact g.recordValid

theorem recordFields (e : Loaded load a) (h : RecordReady a s) :
    let y := Quic.RecordAt.ARM64.inputWords s
    Quic.RecordAt.RingLayout y.ringBase y.head y.capacity y.index := by
  rw [recordWords e h]
  exact e.input.valid.layout

end Quic.RecordSent.ARM64
