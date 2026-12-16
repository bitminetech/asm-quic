import Proofs.QuicRefLostRISCV64Fill
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



structure StreamReady (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  scratch : Scratch s
  pc : AtSite a s (callOffset .stream)
  ptr : HasWord s 10 (livePtr a)
  request : HasWord s 11 ((buffers a).arg .linuxRV)
  packed : Packed a (bytes a s)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

def streamSetup (p : Buffers) : List Event :=
  [event p 216]

theorem stream_ready (e : Loaded l a) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a)) s t ∧ StreamReady a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have c : At (a := a) l s 216 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have plus := one_addi (src := 2) (dst := 11) e c (by decide) (by decide) (by decide)
    (frame p) h.sp 80 rfl
  let t := regStep l.actualEntry 216 s 11 (p.arg .linuxRV)
  refine ⟨t,?_,⟨regStep_keeps h.sp (by decide) (by decide) (by decide),
    plus.2.frame,h.saved,h.writes⟩,h.scratch.regStep,?_,
    regStep_keeps h.ptr (by decide) (by decide) (by decide),word_set (by decide) _,h.packed,h.stack⟩
  · unfold streamSetup event
    rw [buffer_entry e]
    exact plus.1
  · unfold AtSite
    rw [buffer_entry e]
    exact plus.2.pc

structure StreamStart (a : Invocation) (s : RAMMachine) : Prop extends Launched a .stream s where
  ptr : HasWord s 10 (livePtr a)
  request : HasWord s 11 ((buffers a).arg .linuxRV)
  packed : Packed a (bytes a s)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

theorem stream_start (e : Loaded l a) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a) ++ [callEvent (buffers a) .stream]) s t ∧
      StreamStart a t := by
  obtain ⟨u,path,ready⟩ := stream_ready e h
  obtain ⟨run,entered,_⟩ := launch_site e ready.toControl _ ready.pc ready.scratch
  exact ⟨_,path.append run,entered,
    launch_word _ _ ready.ptr (by decide) (by decide) (by decide),
    launch_word _ _ ready.request (by decide) (by decide) (by decide),ready.packed,
    ready.stack⟩

end Quic.RefLost.RISCV64
