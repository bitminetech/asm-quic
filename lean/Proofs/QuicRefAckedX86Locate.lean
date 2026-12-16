import Proofs.QuicRefAckedX86Boot
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

structure Located (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry 15
  state : s.regs.rdi = (buffers a).state
  arg : s.regs.rsi = (buffers a).request
  base : s.regs.rbx = (buffers a).state
  refPtr : s.regs.rbp = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

def locateTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 6,3,[]⟩,⟨addr p.entry 9,3,[(.read,p.request,8)]⟩,⟨addr p.entry 12,3,[]⟩]

theorem locate_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  let u := scalar p.entry s 6
  let v := scalar p.entry u 9
  let t := scalar p.entry v 12
  have c : Control a s := ⟨h.running,h.sp,h.fixed,h.spills,h.writes.weaken fun _ => Or.inr⟩
  have image := c.image e
  have code := canonical_code e
  have r : u.regs.rsi = p.request := h.arg
  have path := scalarStep (s := s) 6 (by decide) image h.pc h.running code
    targets.lookup targets.stream targets.reset (by intro h; contradiction)
    (scalarStep (s := u) 9 (by decide) image rfl h.running code
      targets.lookup targets.stream targets.reset (by intro h; contradiction)
      (scalarStep (s := v) 12 (by decide) image rfl h.running code
        targets.lookup targets.stream targets.reset (by intro h; contradiction) (.stop t)))
  have offset : s.mem.readSize .q s.regs.rsi = input a := by
    rw [h.arg]
    simpa [input,refOffset] using input_read e.geometry h.writes 0 (by decide)
  refine ⟨t,by simpa only [locateTrace,observe,r] using path,
    ⟨h.running,h.sp,h.fixed,h.spills,c.writes⟩,rfl,h.state,h.arg,h.state,?_,h.writes⟩
  change s.mem.readSize .q s.regs.rsi + s.regs.rdi = _
  rw [h.state,offset,BitVec.add_comm]; rfl

end Quic.RefAcked.X86_64
