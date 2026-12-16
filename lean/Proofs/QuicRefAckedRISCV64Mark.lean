import Proofs.QuicRefAckedReset
import Proofs.QuicRefAckedRISCV64Live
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




theorem flags_slot (e : Loaded l a) (live : answer a ≠ 0) :
    FlagSlot (buffers a) (answer a) := by
  obtain ⟨fit,_,aligned⟩ := a.input.live live
  exact e.geometry.flags fit aligned

structure MarkReady (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  scratch : Scratch s
  pc : AtSite a s (callOffset .reset)
  flags : HasWord s 10 (flagsPtr (buffers a) (answer a))
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

def markSetup (p : Buffers) : List Event :=
  [event p 96,event p 98]

theorem mark_ready (e : Loaded l a) (h : Selected a s)
    (pc : AtSite a s 96) :
    ∃ t, Steps (buffers a).entry (markSetup (buffers a)) s t ∧ MarkReady a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have c : At (a := a) l s 96 := ⟨by rw [← base];exact pc,h.fixed⟩
  have add := one_add (lhs := 10) (rhs := 9) (dst := 10) e c (by decide) (by decide)
    (by decide) (by decide) (answer a) p.state h.result h.base rfl
  dsimp only at add
  rw [BitVec.add_comm (answer a) p.state] at add
  let u := regStep l.actualEntry 96 s 10 (p.state + answer a)
  have cu : At (a := a) l u 98 := add.2
  have plus := one_addi (src := 10) (dst := 10) e cu (by decide) (by decide) (by decide)
    (p.state + answer a) (word_set (by decide) _) 48 rfl
  have su : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  let t := regStep l.actualEntry 98 u 10 (flagsPtr p (answer a))
  refine ⟨t,?_,⟨regStep_keeps su (by decide) (by decide) (by decide),
    plus.2.frame,h.saved,h.writes⟩,h.scratch.regStep.regStep,?_,word_set (by decide) _,h.stack⟩
  · unfold markSetup event
    rw [buffer_entry e]
    exact add.1.append plus.1
  · unfold AtSite
    rw [buffer_entry e]
    exact plus.2.pc

structure MarkStart (a : Invocation) (s : RAMMachine) : Prop extends Launched a .reset s where
  flags : HasWord s 10 (flagsPtr (buffers a) (answer a))
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

theorem mark_start (e : Loaded l a) (h : Selected a s)
    (pc : AtSite a s 96) :
    ∃ t, Steps (buffers a).entry (markSetup (buffers a) ++ [callEvent (buffers a) .reset]) s t ∧
      MarkStart a t := by
  obtain ⟨u,path,ready⟩ := mark_ready e h pc
  obtain ⟨run,entered,_⟩ := launch_site e ready.toControl _ ready.pc ready.scratch
  exact ⟨_,path.append run,entered,
    launch_word _ _ ready.flags (by decide) (by decide) (by decide),
    ready.stack⟩

end Quic.RefAcked.RISCV64
