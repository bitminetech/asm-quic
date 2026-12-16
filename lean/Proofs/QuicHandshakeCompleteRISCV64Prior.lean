import Proofs.QuicHandshakeCompleteFields
import Proofs.QuicHandshakeCompleteRISCV64Start
import Proofs.QuicHandshakeCompleteGeometry

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




open Quic.HeapAlloc (Write readLE)
open Quic.RangesAdd (readWord)

theorem Boot.view (h : Boot a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  h.writes.state e.geometry

theorem prior_word {orig : Bytes} (h : View (buffers a) (arena a s) orig) (e : Loaded l a)
    {v : Address} {d : Nat} (f : Field (buffers a) v d) : mappedBytes (mapping a s) v 8 = readWord orig d := by
  rw [← h.word f.fit]
  have eq := mappedWord (v := v) (f.valid e.geometry)
    (show bytes a s = bytes a s from rfl)
  rw [eq,f.pos]
  exact stateWord e.geometry _ f.fit

theorem written_shift (e : Loaded l a) {v : Address} {d : Nat} (f : Field (buffers a) v d)
    (s : RAMMachine) (w : Address) :
    bytes a (patch s (a.physical v) 8 w) =
      written (bytes a s) v w := by
  have scope : canWrite (buffers a) v 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have eq := storeBytes (s := s) (v := v) e (f.valid e.geometry) scope 0 w rfl
  refine Eq.trans (bytes_mem_congr (a := a) ?_) eq
  change _ = (patch (stage l.actualEntry 0 s) (a.physical v) 8 (w.setWidth 64)).mem
  rw [BitVec.setWidth_eq];rfl

theorem word_effect {orig : Bytes} (h : View (buffers a) (arena a s) orig) (e : Loaded l a)
    {v : Address} {d : Nat} (f : Field (buffers a) v d)
    (w : Address) (mem : bytes a t = written (bytes a s) v w) :
    View (buffers a) (arena a t) (StreamLost.writeWord orig d w) := by
  have wr := arenaStore e.geometry (bytes a s) f.fit w.isLt
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,Quic.HandshakeComplete.Machine.RISCV64.ptr] at wr
  unfold arena
  rw [mem,f.pos,wr]
  exact h.write ⟨_,8,w.toNat⟩

end Quic.HandshakeComplete.Machine.RISCV64
