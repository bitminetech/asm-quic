import Proofs.QuicConfirmX86Locals

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

structure Pointed (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s 20
  base : s.regs.rdi = (buffers a).state
  connPtr : s.regs.rbx = connection a
  request : s.regs.rsi = (buffers a).request
  savedBase : s.regs.rbp = (buffers a).state
  view : View (buffers a) (arena a s) (confirm (arena a a.initial) (index a))

def pointTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨addr p.entry 15,5,[(.read,connection a + 72,8),(.write,(connection a + 72),8)]⟩]

theorem point_run (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (pointTrace a) s t ∧ Pointed a t := by
  let p := buffers a
  have field := Input.connField (mem := (bytes a.initial.mem)) (p := p) a.input 72 (by decide) (by decide)
  have read := prior_word h.view e field
  have image := h.image e
  have code := canonical_code e
  let t := scalar p.entry s 15
  have ptr : s.regs.rbx + 72 = connection a + 72 := by rw [show s.regs.rbx = connection a from h.connPtr]
  have path := scalarStep (s := s) 15 (by decide) image h.pc h.running code (by intro bad;contradiction)
    (.stop t)
  have mem : t.mem = s.mem.writeSize .q ((connection a + 72)) (RangesAdd.readWord (arena a a.initial) (index a+72) ||| 8) := by
    change s.mem.writeSize .q (s.regs.rbx + 72) (s.mem.readSize .q (s.regs.rbx+72) ||| 8) = _
    have value : s.mem.readSize .q (s.regs.rbx+72) = RangesAdd.readWord (arena a a.initial) (index a+72) := by
      rw [h.connPtr]; exact read
    rw [value,ptr]
  obtain ⟨ctrl,view⟩ := Control.store h.toControl e h.view field
    (RangesAdd.readWord (arena a a.initial) (index a+72) ||| 8) mem h.running h.sp h.fixed
  refine ⟨t,?_,ctrl,rfl,h.base,h.connPtr,h.request,h.savedBase,?_⟩
  · simpa only [pointTrace,observe,ptr,h.connPtr] using path
  · rw [← confirm_flags]
    exact view

end Quic.Confirm.Machine.X86_64
