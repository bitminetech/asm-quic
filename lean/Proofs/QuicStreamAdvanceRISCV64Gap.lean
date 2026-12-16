import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Field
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

def gapTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 24 [(.read,streamAddress p k + 208,8)],
   event p 28 [(.read,streamAddress p k + 216,8)],
   event p 32 [(.read,streamAddress p k + 112,8)],
   event p 36]

theorem gapTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ gapTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [gapTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · apply siteBound g 24 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 208 8 (by decide) (by decide))
  · apply siteBound g 28 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 216 8 (by decide) (by decide))
  · apply siteBound g 32 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))
  · apply siteBound g 36 (by decide)
    simp

theorem testGap (e : Loaded l a) (ctl : Control a s)
    (pc : Located a s 24) (scratch : Scratch s) (view : View (buffers a) (arena a s) m)
    (base : HasWord s 5 (streamPtr a))
    {r : Interval} {rs : List Interval} (shape : pending (streamKey a) m = r :: rs) :
    let f := frontier (streamKey a) m
    ∃ t, Segment a d (gapTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if f.toNat < r.start.toNat then 68 else 40) ∧
      Control a t ∧ Scratch t ∧ bytes a t = bytes a s ∧
      HasWord t 5 (streamPtr a) ∧ HasWord t 12 r.stop ∧ HasWord t 13 f := by
  let p := buffers a
  let f := frontier (streamKey a) m
  have safe := gapTraceSafe e.geometry (tableFit a)
  let s24 := regStep l.actualEntry 24 s 7 r.start
  have v24 : View (buffers a) (arena a s) m := by exact view
  have step24 := readStream (dst := 7) e (locate e ctl pc) (by decide) (by decide) base v24
    208 (by decide) (by decide) (by rfl) (by rfl)
  have stored24 : readWord m (streamKey a + 208) = r.start := (fields shape).1
  dsimp only at step24
  rw [stored24] at step24
  have pc24 : At (a := a) l s24 28 := step24.2
  have run24 : Tracked l.actualEntry a.callee.actualEntry
      [event p 24 [(.read,streamPtr a + 208,8)]] s s24 := by
    have word : s.regs.get? .x5 = some (streamPtr a) := base
    have obs : observe (address l.actualEntry 24) 24 s =
        event p 24 [(.read,streamPtr a + 208,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      simp only [observe,reg,word,Option.getD_some]
    rw [← obs];exact step24.1
  have mem24 : bytes a s24 = bytes a s := bytes_mem_congr (s := s24) (t := s) rfl
  have w24_2 : HasWord s24 2 (frame p) :=
    regStep_keeps ctl.sp (by decide) (by decide) (by decide)
  have w24_5 : HasWord s24 5 (streamPtr a) :=
    regStep_keeps base (by decide) (by decide) (by decide)
  have w24_7 : HasWord s24 7 r.start := word_set (by decide) _
  let s28 := regStep l.actualEntry 28 s24 12 r.stop
  have v28 : View (buffers a) (arena a s24) m := by unfold arena;rw [mem24];exact view
  have step28 := readStream (dst := 12) e pc24 (by decide) (by decide) w24_5 v28
    216 (by decide) (by decide) (by rfl) (by rfl)
  have stored28 : readWord m (streamKey a + 216) = r.stop := (fields shape).2
  dsimp only at step28
  rw [stored28] at step28
  have pc28 : At (a := a) l s28 32 := step28.2
  have run28 : Tracked l.actualEntry a.callee.actualEntry
      [event p 28 [(.read,streamPtr a + 216,8)]] s24 s28 := by
    have word : s24.regs.get? .x5 = some (streamPtr a) := w24_5
    have obs : observe (address l.actualEntry 28) 28 s24 =
        event p 28 [(.read,streamPtr a + 216,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      simp only [observe,reg,word,Option.getD_some]
    rw [← obs];exact step28.1
  have mem28 : bytes a s28 = bytes a s := bytes_mem_congr (s := s28) (t := s) rfl
  have w28_2 : HasWord s28 2 (frame p) :=
    regStep_keeps w24_2 (by decide) (by decide) (by decide)
  have w28_5 : HasWord s28 5 (streamPtr a) :=
    regStep_keeps w24_5 (by decide) (by decide) (by decide)
  have w28_7 : HasWord s28 7 r.start :=
    regStep_keeps w24_7 (by decide) (by decide) (by decide)
  have w28_12 : HasWord s28 12 r.stop := word_set (by decide) _
  let s32 := regStep l.actualEntry 32 s28 13 f
  have v32 : View (buffers a) (arena a s28) m := by unfold arena;rw [mem28];exact view
  have step32 := readStream (dst := 13) e pc28 (by decide) (by decide) w28_5 v32
    112 (by decide) (by decide) (by rfl) (by rfl)
  have stored32 : readWord m (streamKey a + 112) = f := rfl
  dsimp only at step32
  rw [stored32] at step32
  have pc32 : At (a := a) l s32 36 := step32.2
  have run32 : Tracked l.actualEntry a.callee.actualEntry
      [event p 32 [(.read,streamPtr a + 112,8)]] s28 s32 := by
    have word : s28.regs.get? .x5 = some (streamPtr a) := w28_5
    have obs : observe (address l.actualEntry 32) 32 s28 =
        event p 32 [(.read,streamPtr a + 112,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      simp only [observe,reg,word,Option.getD_some]
    rw [← obs];exact step32.1
  have mem32 : bytes a s32 = bytes a s := bytes_mem_congr (s := s32) (t := s) rfl
  have w32_2 : HasWord s32 2 (frame p) :=
    regStep_keeps w28_2 (by decide) (by decide) (by decide)
  have w32_5 : HasWord s32 5 (streamPtr a) :=
    regStep_keeps w28_5 (by decide) (by decide) (by decide)
  have w32_7 : HasWord s32 7 r.start :=
    regStep_keeps w28_7 (by decide) (by decide) (by decide)
  have w32_12 : HasWord s32 12 r.stop :=
    regStep_keeps w28_12 (by decide) (by decide) (by decide)
  have w32_13 : HasWord s32 13 f := word_set (by decide) _
  have step := one_less (lhs := 13) (rhs := 7) (target := 68) e pc32 (by decide)
    32 f r.start (by decide) (by decide) w32_13 w32_7 (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 36) 36 s32 = event p 36 := by
    unfold event;rw [show p.entry = _ from buffer_entry e];rfl
  simp only [obs] at step
  have av : Scratch s32 := scratch.regStep.regStep.regStep
  by_cases gap : f.toNat < r.start.toNat
  · rw [if_pos gap,if_pos gap] at step
    let u := jumpStep l.actualEntry 36 s32 (address l.actualEntry 68)
    have last : bytes a u = bytes a s := bytes_mem_congr (s := u) (t := s) rfl
    have atEnd : At (a := a) l u (if f.toNat < r.start.toNat then 68 else 40) := by
      rw [if_pos gap];exact step.2
    have run := steps_append run24 (steps_append run28 (steps_append run32 step.1))
    exact ⟨u,Segment.straight (rawPath e run) safe,locateAt e atEnd,
      ctl.same atEnd.frame (jump_keeps w32_2 (by decide) (by decide)) last,av.jumpStep,last,
      jump_keeps w32_5 (by decide) (by decide),
      jump_keeps w32_12 (by decide) (by decide),
      jump_keeps w32_13 (by decide) (by decide)⟩
  · rw [if_neg gap,if_neg gap] at step
    let u := skipStep l.actualEntry 36 s32
    have last : bytes a u = bytes a s := bytes_mem_congr (s := u) (t := s) rfl
    have atEnd : At (a := a) l u (if f.toNat < r.start.toNat then 68 else 40) := by
      rw [if_neg gap];exact step.2
    have run := steps_append run24 (steps_append run28 (steps_append run32 step.1))
    exact ⟨u,Segment.straight (rawPath e run) safe,locateAt e atEnd,
      ctl.same atEnd.frame (skip_keeps w32_2 (by decide) (by decide)) last,av.skipStep,last,
      skip_keeps w32_5 (by decide) (by decide),
      skip_keeps w32_12 (by decide) (by decide),
      skip_keeps w32_13 (by decide) (by decide)⟩

end Quic.StreamAdvance.RISCV64
