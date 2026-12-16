import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossX86RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RecordCode
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {i : Nat} {item : Expected.Slot}

theorem RecordStart.core (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    RecordAt.X86_64.EqualEntry s (d.load .record).actualEntry a.readable a.writable a.executable := by
  let p := buffers a
  have g := e.geometry
  have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp]; exact h.sp
  have bytes : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.child_valid
  rw [bytes] at stack
  refine ⟨h.running,h.child z,?_,?_,?_,?_,?_,h.stack_align e,?_,?_,?_,?_,?_,z.valid,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,(h.lookup e valid atSlot).layout⟩
  · rw [destination (bound_calls e d)];exact h.pc
  · rw [h.link];exact canonical_code e 332 (by decide)
  · rw [h.conn];exact a.input.conn_align g
  · rw [h.input_ptr];exact g.work_align (initial_align e)
  · rw [h.output_ptr];exact g.lookup_align (initial_align e)
  · exact (congrArg Prod.fst h.fixed).trans e.directionClear
  · rw [h.conn];exact a.input.conn_valid g
  · rw [h.input_ptr];exact g.index_valid
  · rw [h.output_ptr];exact g.lookup_valid
  · rw [sp];exact stack
  · rw [h.conn]
    exact fun j hj => (e.readable _ (.inl (offset_in g.stateValid (a.input.connArea g) (show j < 2520 by omega)))).1
  · rw [h.input_ptr]
    exact fun _ hi => (e.readable _ (.inr (.inr (stack_in (offset_in g.write_valid g.index_area hi))))).1
  · rw [h.output_ptr]
    exact fun _ hi => (e.writable _ (.inr (offset_in g.write_valid g.lookup_area hi))).1
  · rw [sp]
    have area := g.child_area
    rw [bytes] at area
    exact fun _ hi => (e.readable _ (.inr (.inr (stack_in (offset_in g.write_valid area hi))))).1
  · exact fun _ hi => (z.executable _ (address_inside _ z.valid hi)).1
  · rw [h.conn,h.output_ptr];exact fun _ _ hi hj => Ne.symm (a.input.lookup_conn g hj hi)
  · rw [h.input_ptr,h.output_ptr];exact fun _ _ hi hj => Ne.symm (g.lookup_index hj hi)
  · rw [sp,h.output_ptr];exact fun _ _ hi hj => Ne.symm (g.lookup_link hj (by rw [bytes];exact hi))
  · rw [h.output_ptr]
    intro i j hi hj eq
    have hit := g.lookup_byte hj
    rw [← eq] at hit
    exact g.lookup_separate z.stack _ hit (address_inside _ z.valid hi)

end Quic.DetectLoss.Machine.X86_64
