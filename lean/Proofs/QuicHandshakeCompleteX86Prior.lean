import Proofs.QuicHandshakeCompleteFields
import Proofs.QuicHeapAllocX86Invariant
import Proofs.QuicHandshakeCompleteX86Start
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


open Quic.HeapAlloc (Write readLE)
open Quic.RangesAdd (readWord)

theorem Boot.view (h : Boot a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.writes e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)

theorem prior_word {orig : Bytes} (h : View (buffers a) (arena a s) orig) (e : Loaded l a)
    {v : Address} {d : Nat} (f : Field (buffers a) v d) : s.mem.readSize .q v = readWord orig d := by
  rw [← h.word f.fit]
  rw [f.pos]
  apply BitVec.eq_of_toNat_eq
  rw [read_arena s.mem e.geometry.stateValid f.fit,StreamAdvance.wordNat]
  rfl

theorem arena_store (p : Buffers) (m : Mem) (valid : p.ram.Valid)
    {off : Nat} (fit : off + 8 ≤ p.extent) (value : Nat) :
    stateBytes (bytes (m.writeSize .q (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value))) p =
      (Write.mk off 8 value).apply (stateBytes (bytes m) p) := by
  let q : Quic.HeapAlloc.Registered.Buffers := ⟨0,p.state,0,0,0,0,p.extent⟩
  have nat : (p.state + BitVec.ofNat 64 off).toNat = p.state.toNat + off :=
    offset_nat valid fit (by decide : 0 < 8)
  have endFit : (p.state + BitVec.ofNat 64 off).toNat+8 ≤ 2^64 := by
    change p.state.toNat+p.extent ≤ 2^64 at valid
    omega
  have formula := Quic.HeapAlloc.X86_64.writeWord m _ value endFit
  rw [nat] at formula
  change stateBytes (Quic.HeapAlloc.X86_64.bytes _) p = _
  rw [formula]
  exact Quic.HeapAlloc.Registered.relocate_writes (bytes m) q [⟨off,8,value⟩]

theorem word_effect {orig : Bytes} (h : View (buffers a) (arena a s) orig) (e : Loaded l a)
    {v : Address} {d : Nat} (f : Field (buffers a) v d)
    (w : Address) (mem : t.mem = s.mem.writeSize .q v w) :
    View (buffers a) (arena a t) (StreamLost.writeWord orig d w) := by
  have wr := arena_store (buffers a) s.mem e.geometry.stateValid f.fit w.toNat
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at wr
  unfold arena
  rw [mem,f.pos,wr]
  exact h.write ⟨_,8,w.toNat⟩

end Quic.HandshakeComplete.Machine.X86_64
