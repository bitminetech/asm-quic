import Proofs.QuicRefLostX86Byte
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

structure Gate (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  state : s.regs.rdi = (buffers a).state
  arg : s.regs.rsi = (buffers a).request
  base : s.regs.rbx = (buffers a).state
  refPtr : s.regs.rbp = frameRef a
  connPtr : s.regs.r12 = connection a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

structure Tagged (a : Invocation os) (s : Cpu) : Prop extends Gate a s where
  pc : s.rip = addr (buffers a).entry 30
  value : s.regs.rax = (tag a).toBitVec.setWidth 64

def tagEvent (p : Buffers) (ref : Address) : Event :=
  ⟨addr p.entry 26,4,[(.read,ref,1)]⟩

private theorem asByte (b : BitVec 8) :
    b.setWidth 64 &&& 255 = b.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h : i < 8
  · have bit : (255#64).getLsbD i = true := by
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [bit]
  · simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_of_ge b i (by omega)]

theorem read_tag (e : Loaded l a) (targets : Targets (buffers a)) (h : Located a s) :
    ∃ t, Steps (buffers a).entry [tagEvent (buffers a) (frameRef a)] s t ∧ Tagged a t := by
  let t := scalar (buffers a).entry s 26
  have step := scalarStep (s := s) 26 (by decide) (h.image e) h.pc h.running
    (canonical_code e) targets.space targets.lookup targets.stream (by intro h; contradiction) (.stop t)
  refine ⟨t,by simpa only [observe,tagEvent,h.refPtr] using step,
    ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,?_⟩
  change s.mem.readSize .b s.regs.rbp &&& 255 = _
  have byte : s.mem.readSize .b s.regs.rbp = (s.mem.read s.regs.rbp).setWidth 64 := by
    simp [Mem.readSize,Mem.readN,Size.bytes]
  rw [byte,asByte,h.refPtr,tag_read e h.stack]

end Quic.RefLost.X86_64
