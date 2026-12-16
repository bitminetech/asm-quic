import Proofs.QuicHandshakeCompleteX86Locals

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

def tlsPtr (a : Invocation os) :=
  (buffers a).state + RangesAdd.readWord (arena a a.initial) (index a + 2032)

structure Pointed (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s 30
  base : s.regs.rdi = (buffers a).state
  connPtr : s.regs.rbx = connection a
  request : s.regs.rsi = (buffers a).request
  view : View (buffers a) (arena a s) (staged (arena a a.initial) (index a))

def pointTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨addr p.entry 12,7,[(.read,connection a + 2032,8)]⟩,
   ⟨addr p.entry 19,3,[]⟩,
   ⟨addr p.entry 22,8,[(.write,tlsPtr a,8)]⟩]

theorem point_run (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (pointTrace a) s t ∧ Pointed a t := by
  let p := buffers a
  have field := Input.connField (mem := (bytes a.initial.mem)) (p := p) a.input 2032 (by decide) (by decide)
  have read := prior_word h.view e field
  have image := h.image e
  have tls := tls_field (mem := (bytes a.initial.mem)) (p := p) a.input
  have code := canonical_code e
  let u := scalar p.entry s 12
  let v := scalar p.entry u 19
  let t := scalar p.entry v 22
  have ptr : v.regs.rbp = tlsPtr a := by
    change s.mem.readSize .q (s.regs.rbx + 2032) + s.regs.rdi = _
    rw [h.base,h.connPtr,BitVec.add_comm]
    exact congrArg (fun z => p.state + z) read
  have path := scalarStep (s := s) 12 (by decide) image h.pc h.running code (by intro bad;contradiction)
    (scalarStep (s := u) 19 (by decide) image rfl h.running code (by intro bad;contradiction)
    (scalarStep (s := v) 22 (by decide) image rfl h.running code (by intro bad;contradiction)
    (.stop t)))
  have mem : t.mem = s.mem.writeSize .q (tlsPtr a) 9 := by
    change s.mem.writeSize .q (v.regs.rbp) 9 = _
    rw [ptr]
  obtain ⟨ctrl,view⟩ := Control.store h.toControl e h.view tls
    9 mem h.running h.sp h.fixed
  refine ⟨t,?_,ctrl,rfl,h.base,h.connPtr,h.request,?_⟩
  · simpa only [pointTrace,observe,ptr,h.connPtr] using path
  · rw [DiscardSpace.Registered.word_bytes] at view
    exact view

end Quic.HandshakeComplete.Machine.X86_64
