import Proofs.QuicDetectLossNested
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64ScanTest
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def workWord (p : Buffers) (i : Nat) := slot p (112 + i)
def putWork (p : Buffers) (m : Bytes) (i : Nat) (v : Address) := written m (workWord p i) v
def getWork (p : Buffers) (m : Bytes) (i : Nat) := wordAt m (workWord p i)

theorem work_base (p : Buffers) : p.work .linuxRV = workWord p 0 := by
  rfl

variable {m : Bytes}

theorem Spills.workPut (h : Spills p s m) (g : Geometry .linuxRV p) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) : Spills p s (putWork p m i v) := by
  have keep (j : Nat) (hj : j+8 ≤ 112) :
      wordAt (putWork p m i v) (slot p j) = wordAt m (slot p j) :=
    slotKeep g m (112 + i) j (by omega) (by omega) (by omega) v
  exact ⟨(keep 0 (by decide)).trans h.saved1,
    (keep 8 (by decide)).trans h.saved8,
    (keep 16 (by decide)).trans h.saved9,
    (keep 24 (by decide)).trans h.saved18,
    (keep 32 (by decide)).trans h.saved19,
    (keep 40 (by decide)).trans h.saved20,
    (keep 48 (by decide)).trans h.saved21,
    (keep 56 (by decide)).trans h.saved22,
    (keep 64 (by decide)).trans h.saved23,
    (keep 72 (by decide)).trans h.saved24,
    (keep 80 (by decide)).trans h.saved25,
    (keep 88 (by decide)).trans h.saved26,
    (keep 96 (by decide)).trans h.saved27⟩

theorem work_written (g : Geometry .linuxRV p) (m : Bytes) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    getWork p (putWork p m i v) i = v :=
  wordWritten _ _ _

theorem work_frame (g : Geometry .linuxRV p) (m : Bytes) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    MemoryFrame (p.stackWrite .linuxRV).Contains m (putWork p m i v) :=
  MemoryFrame.store _ _ _ (stackFit g (d := 112 + i) (by omega)).1

theorem Control.workStore (e : Loaded l a) (h : Control a s) {m : Bytes}
    (prior : View (buffers a) (arena a s) m) (i : Nat) (fit : i+8 ≤ 32) (v : Address)
    (mem : (bytes a t) = putWork (buffers a) (bytes a s) i v)
    (sp : HasWord t 2 (frame (buffers a))) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) m ∧
    getWork (buffers a) (bytes a t) i = v := by
  have stack := work_frame e.geometry (bytes a s) i fit v
  have saves := h.saved.workPut e.geometry i fit v
  have read := work_written e.geometry (bytes a s) i fit v
  rw [← mem] at stack saves read
  refine ⟨⟨sp,fixed,saves,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,?_,read⟩
  exact View.trans (stack.state e.geometry) prior

theorem work_output (p : Buffers) : p.work .linuxRV + 8 = workWord p 8 := by
  rw [work_base]
  unfold workWord slot
  rw [BitVec.add_assoc];rfl

theorem work_keep (g : Geometry .linuxRV p) (m : Bytes) (i j : Nat)
    (wr : i+8 ≤ 32) (rd : j+8 ≤ 192) (apart : 112 + i+8 ≤ j ∨ j+8 ≤ 112 + i) (v : Address) :
    wordAt (putWork p m i v) (slot p j) = wordAt m (slot p j) :=
  slotKeep g m (112 + i) j (by omega) (by omega) (by omega) v

structure RecordStart (a : Invocation) (s : RAMMachine) (i : Nat) : Prop extends Launched a .record s where
  bound : i < a.input.x.occupied.length
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  ptr : HasWord s 19 (spacePtr a)
  number : HasWord s 23 (largest a)
  delay : HasWord s 20 (delayW a.input.x)
  cutoff : HasWord s 21 (cutoffW a.input.x)
  latest : HasWord s 24 (latestLossW a.input.x i)
  cursor : HasWord s 22 (BitVec.ofNat 64 i)
  first : getLocal (buffers a) (bytes a s) 32 = (earliestW (prefixCursor a.input.x i).2)
  last : getLocal (buffers a) (bytes a s) 40 = (lastW (prefixCursor a.input.x i).2)
  span : getLocal (buffers a) (bytes a s) 48 = (bestW (prefixCursor a.input.x i).2)
  history : getLocal (buffers a) (bytes a s) 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x i).1
  remaining : getLocal (buffers a) (bytes a s) 24 = BitVec.ofNat 64 (prefixCursor a.input.x i).1.length
  conn : HasWord s 10 (connection a)
  arg : HasWord s 11 (workWord (buffers a) 0)
  out : HasWord s 12 (workWord (buffers a) 8)
  word : getWork (buffers a) (bytes a s) 0 = BitVec.ofNat 64 i

end Quic.DetectLoss.Machine.RISCV64
