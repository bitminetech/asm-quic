import Proofs.QuicRefAckedRISCV64MarkChild
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




open Quic.HeapAlloc (Write readLE)
open Quic.RangesAdd (readWord)

def oldFlags (a : Invocation) :=
  readWord (arena a a.initial) (StreamAdvance.flagsField (answer a).toNat)

def newFlags (a : Invocation) := StreamResetAcked.mark (oldFlags a)

theorem MarkStart.view (h : MarkStart a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  h.stack.state e.geometry

theorem MarkStart.prior (h : MarkStart a s) (e : Loaded l a)
    (f : FlagSlot (buffers a) (answer a)) : mappedBytes (mapping a s) (flagsPtr (buffers a) (answer a)) 8 = oldFlags a := by
  unfold oldFlags
  rw [← (h.view e).word f.fit]
  have eq := mappedWord (v := flagsPtr (buffers a) (answer a)) (f.valid e.geometry)
    (show bytes a s = bytes a s from rfl)
  rw [eq,flags_pos]
  exact stateWord e.geometry _ f.fit

theorem written_shift (e : Loaded l a) (f : FlagSlot (buffers a) (answer a))
    (s : RAMMachine) (w : Address) :
    bytes a (patch s (a.physical (flagsPtr (buffers a) (answer a))) 8 w) =
      written (bytes a s) (flagsPtr (buffers a) (answer a)) w := by
  let v := flagsPtr (buffers a) (answer a)
  have scope : canWrite (buffers a) v 8 := ⟨by decide,f.aligned,.inl f.area⟩
  have eq := storeBytes (s := s) (v := v) e (f.valid e.geometry) scope 0 w rfl
  refine Eq.trans (bytes_mem_congr (a := a) ?_) eq
  change _ = (patch (stage l.actualEntry 0 s) (a.physical v) 8 (w.setWidth 64)).mem
  rw [BitVec.setWidth_eq];rfl

theorem MarkStart.effect (h : MarkStart a s) (e : Loaded l a)
    (f : FlagSlot (buffers a) (answer a))
    (mem : bytes a t = written (bytes a s) (flagsPtr (buffers a) (answer a)) (newFlags a)) :
    View (buffers a) (arena a t) (resetSlot (arena a a.initial) (answer a).toNat) := by
  have wr := arenaStore e.geometry (bytes a s) f.fit (newFlags a).isLt
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,Quic.RefAcked.RISCV64.ptr] at wr
  unfold arena
  rw [mem,flags_pos,wr]
  exact (h.view e).write ⟨_,8,(newFlags a).toNat⟩

end Quic.RefAcked.RISCV64
