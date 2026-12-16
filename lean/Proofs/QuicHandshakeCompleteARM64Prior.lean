import Proofs.QuicHandshakeCompleteFields
import Proofs.QuicHandshakeCompleteARM64Start
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




open Quic.HeapAlloc (Write readLE)
open Quic.RangesAdd (readWord)

theorem Boot.view (h : Boot a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.writes e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)

theorem prior_word {orig : Bytes} (h : View (buffers a) (arena a s) orig) (e : Loaded l a)
    {v : Address} {d : Nat} (f : Field (buffers a) v d) : s.mem.read64 v = readWord orig d := by
  rw [← h.word f.fit]
  rw [f.pos]
  apply BitVec.eq_of_toNat_eq
  rw [read_arena s.mem e.geometry.stateValid f.fit,StreamAdvance.wordNat]
  rfl

theorem arena_store (p : Buffers) (m : Memory) (valid : p.ram.Valid)
    {off value : Nat} (fit : off + 8 ≤ p.extent) (small : value < 2^64) :
    stateBytes (bytes (m.write64 (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value))) p =
      (Write.mk off 8 value).apply (stateBytes (bytes m) p) := by
  let q : Quic.HeapAlloc.Registered.Buffers := ⟨0, p.state, 0, 0, 0, 0, p.extent⟩
  have formula := Quic.HeapAlloc.ARM64.state_write64_word (p := q) m off value valid fit small
  have relocated := Quic.HeapAlloc.Registered.relocate_writes (bytes m) q [⟨off, 8, value⟩]
  change stateBytes ((Quic.HeapAlloc.Registered.relocate q ⟨off, 8, value⟩).apply (bytes m)) p = _
    at relocated
  rw [show bytes (m.write64 (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value)) =
    (Quic.HeapAlloc.Registered.relocate q ⟨off, 8, value⟩).apply (bytes m) from formula]
  exact relocated

theorem word_effect {orig : Bytes} (h : View (buffers a) (arena a s) orig) (e : Loaded l a)
    {v : Address} {d : Nat} (f : Field (buffers a) v d)
    (w : Address) (mem : t.mem = s.mem.write64 v w) :
    View (buffers a) (arena a t) (StreamLost.writeWord orig d w) := by
  have wr := arena_store (buffers a) s.mem e.geometry.stateValid f.fit w.isLt
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at wr
  unfold arena
  rw [mem,f.pos,wr]
  exact h.write ⟨_,8,w.toNat⟩

end Quic.HandshakeComplete.Machine.ARM64
