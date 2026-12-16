import Proofs.QuicHandshakeCompleteX86Control
import Proofs.QuicHandshakeCompleteGeometry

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

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)
structure Boot (a : Invocation os) (s : Cpu) : Prop where
  pc : s.rip = addr (buffers a).entry 6
  running : s.ms = none
  sp : s.regs.rsp = frame (buffers a)
  state : s.regs.rdi = (buffers a).state
  arg : s.regs.rsi = (buffers a).request
  fixed : Fixed a s
  spills : Spills (buffers a) a.initial s.mem
  writes : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

private theorem keep0 (b : Address) (s : Cpu) :
    (first b s).regs.rdi = s.regs.rdi := by
  have e0 (u : Cpu) : (scalar b u 0).regs.rdi = u.regs.rdi := rfl
  have e1 (u : Cpu) : (scalar b u 1).regs.rdi = u.regs.rdi := rfl
  have e2 (u : Cpu) : (scalar b u 2).regs.rdi = u.regs.rdi := rfl
  unfold first
  rw [e2,e1,e0]

private theorem keep1 (b : Address) (s : Cpu) :
    (first b s).regs.rsi = s.regs.rsi := by
  have e0 (u : Cpu) : (scalar b u 0).regs.rsi = u.regs.rsi := rfl
  have e1 (u : Cpu) : (scalar b u 1).regs.rsi = u.regs.rsi := rfl
  have e2 (u : Cpu) : (scalar b u 2).regs.rsi = u.regs.rsi := rfl
  unfold first
  rw [e2,e1,e0]

private theorem keep2 (b : Address) (s : Cpu) :
    ambient (first b s) = ambient s := by
  have e0 (u : Cpu) : ambient (scalar b u 0) = ambient u := rfl
  have e1 (u : Cpu) : ambient (scalar b u 1) = ambient u := rfl
  have e2 (u : Cpu) : ambient (scalar b u 2) = ambient u := rfl
  unfold first
  rw [e2,e1,e0]

theorem boot (e : Loaded l a) :
    ∃ s, Steps (buffers a).entry (firstTrace (buffers a)) a.initial s ∧ Boot a s := by
  obtain ⟨spills,writes⟩ := saved e.geometry a.initial a.initial.mem rfl
  obtain ⟨path,pc,sp,running,mem⟩ := first_run e
  rw [← mem] at spills writes
  exact ⟨_,path,pc,running,sp,keep0 _ _,keep1 _ _,⟨keep2 _ _,rfl,rfl,rfl,rfl⟩,spills,writes⟩

end Quic.HandshakeComplete.Machine.X86_64
