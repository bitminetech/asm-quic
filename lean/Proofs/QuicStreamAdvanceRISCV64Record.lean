import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64WriteFlags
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

def flagTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 152 [(.read,streamAddress p k + 48,8)],
   event p 156]

theorem flagTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ flagTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [flagTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 152 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 48 8 (by decide) (by decide))
  · apply siteBound g 156 (by decide)
    simp

def recordTrace (p : Buffers) (k : Nat) := flagTrace p k ++ writeFlagsTrace p k

theorem recordFin (e : Loaded l a) (ctl : Control a s) (pc : Located a s 152)
    (view : View (buffers a) (arena a s) m) (base : HasWord s 5 (streamPtr a)) :
    ∃ t, Segment a d (recordTrace (buffers a) (streamKey a)) s t ∧
      Located a t 164 ∧ Control a t ∧
      View (buffers a) (arena a t) ((markFin (streamKey a) m).apply m) := by
  let p := buffers a
  let k := streamKey a
  let old := readWord m (flagsField k)
  let value := old ||| 64
  have safe := flagTraceSafe e.geometry (tableFit a)
  have op152 := readStream (dst := 6) e (locate e ctl pc) (by decide) (by decide) base
    view 48 (by decide) (by decide) (by rfl) (by rfl)
  have obs152 : observe (address l.actualEntry 152) 152 s = event p 152 [(.read,streamPtr a + 48,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : s.regs.get? .x5 = some (streamPtr a) := base
    simp only [observe,reg,word,Option.getD_some]
  obtain ⟨run152,at152⟩ := op152
  rw [obs152] at run152
  let s152 := regStep l.actualEntry 152 s 6 (old)
  have pc156 : At (a := a) l s152 156 := at152
  have mem152 : bytes a s152 = bytes a s := bytes_mem_congr (s := s152) (t := s) rfl
  have w152_2 : HasWord s152 2 (frame p) := regStep_keeps ctl.sp (by decide) (by decide) (by decide)
  have w152_5 : HasWord s152 5 (streamPtr a) := regStep_keeps base (by decide) (by decide) (by decide)
  have w152_6 : HasWord s152 6 (old) := word_set (by decide) _
  have op156 := one_ori (src := 6) (dst := 6) e pc156 (by decide) (by decide) (by decide) old w152_6 64 (by rfl)
  have obs156 : observe (address l.actualEntry 156) 156 s152 = event p 156 := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    rfl
  obtain ⟨run156,at156⟩ := op156
  rw [obs156] at run156
  let s156 := regStep l.actualEntry 156 s152 6 (value)
  have pc160 : At (a := a) l s156 160 := at156
  have mem156 : bytes a s156 = bytes a s := bytes_mem_congr (s := s156) (t := s) rfl
  have w156_2 : HasWord s156 2 (frame p) := regStep_keeps w152_2 (by decide) (by decide) (by decide)
  have w156_5 : HasWord s156 5 (streamPtr a) := regStep_keeps w152_5 (by decide) (by decide) (by decide)
  have w156_6 : HasWord s156 6 (value) := word_set (by decide) _
  have run := steps_append run152 (run156)
  have cw := ctl.same pc160.frame w156_2 mem156
  have vw : View p (arena a s156) m := by unfold arena;rw [mem156];exact view
  obtain ⟨t,path,pt,ct,vt,_⟩ := writeFlags (d := d) e cw (locateAt e pc160) vw w156_5 w156_6
  exact ⟨t,(Segment.straight (rawPath e run) safe).append path,pt,ct,vt⟩

end Quic.StreamAdvance.RISCV64
