import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossARM64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RecordCode
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

theorem RecordStart.core (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    RecordAt.ARM64.EqualEntry (d.load .record).actualEntry s := by
  let p := buffers a
  have g := e.geometry
  have conn : s.readReg64 (.gpr 0) = connection a := h.conn
  have arg : s.readReg64 (.gpr 1) = p.work os.profile := h.input_ptr
  have out : s.readReg64 (.gpr 2) = p.lookupOut os.profile := h.output_ptr
  have read (j : Nat) (room : j+8 ≤ 2520) (align : j%8 = 0) :
      s.mem.canRead (connection a + BitVec.ofNat 64 j) 8 = true :=
    h.writes.readable _ _ (e.readable _ _ (.inl ((a.input.connField j room align).area g)))
  refine ⟨h.child z,h.running,?_,?_,?_,?_,h.stack_align e,?_,?_,?_,z.valid,?_,?_,?_,?_,?_,?_,?_,?_,
    (h.lookup e valid atSlot).layout⟩
  · rw [destination (bound_calls e d)];exact h.pc
  · rw [conn];exact a.input.conn_align g
  · rw [arg];exact g.work_align (initial_align e)
  · rw [out];exact g.lookup_align (initial_align e)
  · rw [conn];exact a.input.conn_valid g
  · rw [arg];exact g.index_valid
  · rw [out];exact g.lookup_valid
  · rw [conn];exact read 2208 (by decide) (by decide)
  · rw [arg];exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr (g.stack_read g.index_area))))
  · rw [conn];exact read 2192 (by decide) (by decide)
  · rw [conn];exact read 2200 (by decide) (by decide)
  · rw [out,h.writes.writeable];exact e.writable _ _ (.inr g.lookup_area)
  · rw [out,conn];exact fun _ hi _ hj => a.input.lookup_conn g hi hj
  · rw [out,arg];exact fun _ hi _ hj => g.lookup_index hi hj
  · rw [out]
    intro i hi j hj eq
    have hit := g.lookup_byte hi
    rw [eq] at hit
    exact g.lookup_separate z.stack _ hit (address_inside _ z.valid hj)

end Quic.DetectLoss.Machine.ARM64
