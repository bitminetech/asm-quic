import Proofs.QuicStreamAckedView
import Proofs.QuicStreamAckedX86Fields
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

structure Control (a : Invocation os) (s : Cpu) : Prop where
  running : s.ms = none
  sp : s.regs.rsp = frame (buffers a)
  fixed : Fixed a s
  saved : Saved (buffers a) a.initial (key a) s.mem
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

theorem Fields.control (h : Fields a s) : Control a s :=
  ⟨h.running,h.sp,h.fixed,h.saved,h.writes.weaken fun _ => Or.inr⟩

theorem Fields.view (h : Fields a s) (g : Geometry os.profile (buffers a)) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.writes g.stateValid fun _ st sp => g.stateApart _ st (stack_in sp)

theorem Control.image (h : Control a s) (e : Loaded l a) :
    readsImage s.mem.read (buffers a).entry x86Image := by
  apply h.writes.image
  · simpa only [buffers,e.caller] using e.wrapperImage
  intro i lt
  apply e.geometry.protect_code
  apply address_inside _ e.geometry.codeValid
  change i < ((buffers a).code os.profile).size
  rw [code_size]
  exact lt

theorem slot_fit (a : Invocation os) : (input a).stream + 352 ≤ (buffers a).extent :=
  Input.slot_fit a.input

theorem streamAddr (a : Invocation os) (d : Nat) :
    streamPtr a + BitVec.ofNat 64 d = ptr (buffers a) ((input a).stream+d) := by
  simp only [streamPtr,key,ptr,BitVec.add_assoc,BitVec.ofNat_add]

theorem stream_scope (e : Loaded l a) (d n : Nat) (fit : d+n ≤ 352) (pos : 0 < n) :
    inside (buffers a).ram (streamPtr a + BitVec.ofNat 64 d) n := by
  rw [streamAddr]
  exact inside_offset e.geometry.stateValid (d := (input a).stream + d)
    (by have := slot_fit a; change _ ≤ (buffers a).extent; omega) pos

theorem field_word (e : Loaded l a) {u : Bytes}
    (h : View (buffers a) (arena a s) u) (d : Nat) (fit : d+8 ≤ 352) :
    s.mem.readSize .q (streamPtr a + BitVec.ofNat 64 d) =
      readWord u ((input a).stream+d) := by
  have bound : (input a).stream + d + 8 ≤ (buffers a).extent := by have := slot_fit a; omega
  rw [streamAddr,← h.word bound]
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat]
  exact read_arena s.mem e.geometry.stateValid bound

end Quic.StreamAcked.X86_64
