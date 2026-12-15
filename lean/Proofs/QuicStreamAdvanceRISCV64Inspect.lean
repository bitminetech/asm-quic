import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64QHead
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

def inspectTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 68 [(.read,slot p 8,8)],
   event p 70 [(.read,streamAddress p k + 72,8)],
   event p 74]

theorem inspectTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ inspectTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [inspectTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 68 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stackFit g (d := 8) (by decide)).1)
  · apply siteBound g 70 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 72 8 (by decide) (by decide))
  · apply siteBound g 74 (by decide)
    simp

theorem inspectEq (p : Buffers) (k : Nat) : testTrace p k = inspectTrace p k := by
  have eq : headAddress p k = streamAddress p k + 72 := (field p k 72).symm
  unfold testTrace inspectTrace
  rw [eq]

theorem inspectHead (e : Loaded l a) (ctl : Control a s) (pc : Located a s 68)
    (view : View (buffers a) (arena a s) m) {off : Nat}
    (head : readLE m (headField (streamKey a)) 8 = off) :
    ∃ t, Segment a d (inspectTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if off = 0 then 132 else 78) ∧ Control a t ∧
      bytes a t = bytes a s ∧
      HasWord t 5 (streamPtr a) ∧ HasWord t 6 (BitVec.ofNat 64 off) := by
  let p := buffers a
  have safe := inspectTraceSafe e.geometry (tableFit a)
  have head' : readLE (arena a s) (headField (streamKey a)) 8 = off := by
    rw [← head]
    exact StreamDropRx.readLE_agree (fun i hi => view _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (streamHeadFits a)))
  have word : wordAt (bytes a s) (headAddress p (streamOf a)) = BitVec.ofNat 64 off :=
    (stateWord e.geometry _ (streamHeadFits a)).trans (congrArg (BitVec.ofNat 64) head')
  obtain ⟨t,path,pt,ct,mt,b,w⟩ := test_head e ctl (locate e ctl pc) _ word
  have small : off < 2^64 := head ▸ StreamDrop.readLE_bound _ _ _
  have zero : BitVec.ofNat 64 off = 0 ↔ off = 0 := by
    rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];rfl
  simp only [zero] at pt
  rw [inspectEq] at path
  exact ⟨t,Segment.straight (rawPath e path) safe,locateAt e pt,ct,mt,b,w⟩

end Quic.StreamAdvance.RISCV64
