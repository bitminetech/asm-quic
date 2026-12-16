import Proofs.QuicRefLostX86Boot
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def req (a : Invocation os) := request (bytes a.initial.mem) (buffers a)
def connection (a : Invocation os) := (buffers a).state + (req a).conn

structure Located (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry 26
  state : s.regs.rdi = (buffers a).state
  arg : s.regs.rsi = (buffers a).request
  base : s.regs.rbx = (buffers a).state
  refPtr : s.regs.rbp = frameRef a
  connPtr : s.regs.r12 = connection a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

def locateTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 10,3,[]⟩,⟨addr p.entry 13,3,[(.read,p.request,8)]⟩,⟨addr p.entry 16,3,[]⟩,
   ⟨addr p.entry 19,4,[(.read,p.request + 8,8)]⟩,⟨addr p.entry 23,3,[]⟩]

theorem locate_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  let u := scalar p.entry s 10
  let v := scalar p.entry u 13
  let w := scalar p.entry v 16
  let y := scalar p.entry w 19
  let t := scalar p.entry y 23
  have c : Control a s := ⟨h.running,h.sp,h.fixed,h.spills,h.writes.weaken fun _ => Or.inr⟩
  have image := c.image e
  have code := canonical_code e
  have r : u.regs.rsi = p.request := h.arg
  have r' : w.regs.rsi = p.request := h.arg
  have path := scalarStep (s := s) 10 (by decide) image h.pc h.running code
    targets.space targets.lookup targets.stream (by intro h; contradiction)
    (scalarStep (s := u) 13 (by decide) image rfl h.running code
      targets.space targets.lookup targets.stream (by intro h; contradiction)
      (scalarStep (s := v) 16 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro h; contradiction)
        (scalarStep (s := w) 19 (by decide) image rfl h.running code
          targets.space targets.lookup targets.stream (by intro h; contradiction)
          (scalarStep (s := y) 23 (by decide) image rfl h.running code
            targets.space targets.lookup targets.stream (by intro h; contradiction) (.stop t)))))
  have offset : s.mem.readSize .q s.regs.rsi = input a := by
    rw [h.arg]
    simpa [input,refOffset] using input_read e.geometry h.writes 0 (by decide)
  refine ⟨t,by simpa only [locateTrace,observe,r,r'] using path,
    ⟨h.running,h.sp,h.fixed,h.spills,c.writes⟩,rfl,h.state,h.arg,h.state,?_,?_,h.writes⟩
  · change s.mem.readSize .q s.regs.rsi + s.regs.rdi = _
    rw [h.state,offset,BitVec.add_comm]; rfl
  · change s.mem.readSize .q (s.regs.rsi + 8) + s.regs.rdi = _
    have conn : s.mem.readSize .q (s.regs.rsi + 8) = (req a).conn := by
      rw [h.arg]
      exact input_read e.geometry h.writes 8 (by decide)
    rw [h.state,conn,BitVec.add_comm]; rfl

end Quic.RefLost.X86_64
