import Proofs.QuicRefAckedRISCV64Fill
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



structure StreamReady (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  scratch : Scratch s
  pc : AtSite a s (callOffset .stream)
  state : HasWord s 10 (buffers a).state
  request : HasWord s 11 ((buffers a).arg .linuxRV)
  packed : Packed a (bytes a s)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

def streamSetup (p : Buffers) : List Event :=
  [event p 86,event p 88]

theorem stream_ready (e : Loaded l a) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a)) s t ∧ StreamReady a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have c : At (a := a) l s 86 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have add := move_reg (src := 9) (dst := 10) e c (by decide) (by decide) (by decide)
    p.state h.base rfl
  let u := regStep l.actualEntry 86 s 10 p.state
  have cu : At (a := a) l u 88 := add.2
  have su : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have plus := one_addi (src := 2) (dst := 11) e cu (by decide) (by decide) (by decide)
    (frame p) su 80 rfl
  have st : HasWord u 10 p.state := word_set (by decide) _
  let t := regStep l.actualEntry 88 u 11 (p.arg .linuxRV)
  refine ⟨t,?_,⟨regStep_keeps su (by decide) (by decide) (by decide),
    plus.2.frame,h.saved,h.writes⟩,h.scratch.regStep.regStep,?_,
    regStep_keeps st (by decide) (by decide) (by decide),word_set (by decide) _,h.packed,h.stack⟩
  · unfold streamSetup event
    rw [buffer_entry e]
    exact add.1.append plus.1
  · unfold AtSite
    rw [buffer_entry e]
    exact plus.2.pc

structure StreamStart (a : Invocation) (s : RAMMachine) : Prop extends Launched a .stream s where
  state : HasWord s 10 (buffers a).state
  request : HasWord s 11 ((buffers a).arg .linuxRV)
  packed : Packed a (bytes a s)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

theorem stream_start (e : Loaded l a) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a) ++ [callEvent (buffers a) .stream]) s t ∧
      StreamStart a t := by
  obtain ⟨u,path,ready⟩ := stream_ready e h
  obtain ⟨run,entered,_⟩ := launch_site e ready.toControl _ ready.pc ready.scratch
  exact ⟨_,path.append run,entered,
    launch_word _ _ ready.state (by decide) (by decide) (by decide),
    launch_word _ _ ready.request (by decide) (by decide) (by decide),ready.packed,
    ready.stack⟩

end Quic.RefAcked.RISCV64
