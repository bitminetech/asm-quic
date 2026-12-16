import Proofs.QuicRefAckedRISCV64Boot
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



structure Located (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry 28)
  state : HasWord s 10 ((buffers a).state)
  arg : HasWord s 11 ((buffers a).request)
  base : HasWord s 9 ((buffers a).state)
  refPtr : HasWord s 8 (frameRef a)
  scratch : Scratch s
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

theorem move_reg (e : Loaded l a) {off src dst : Nat} (h : At (a := a) l s off)
    (site : off ∈ rvSites) (known : ReadableReg src) (writes : WritesReg dst)
    (v : Address) (has : HasWord s src v)
    (enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .RTYPE (r (BitVec.ofNat 5 src),r 0,r (BitVec.ofNat 5 dst),.ADD)) :
    let t := regStep l.actualEntry off s dst v
    Steps l.actualEntry [observe (address l.actualEntry off) off s] s t ∧
      At (a := a) l t (off + instructionWidth off) := by
  have step := one_add (lhs := 0) e h site (by decide) known writes 0 v rfl has enc
  dsimp only at step
  rw [show (0 : Address) + v = v by simp] at step
  exact step

def locateTrace (p : Buffers) : List Event :=
  [event p 22,event p 24 [(.read,p.request,8)],event p 26]

theorem locate_run (e : Loaded l a) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 22 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 22 s 9 p.state
  have m := move_reg (src := 10) (dst := 9) e pc (by decide) (by decide) (by decide)
    p.state h.state rfl
  have uv : At (a := a) l u 24 := m.2
  have arg : HasWord u 11 p.request := (regStep_keeps h.arg (by decide) (by decide) (by decide))
  have st : HasWord u 9 p.state := word_set (by decide) _
  have grant : canRead p p.request 8 := by
    refine ⟨by decide,e.geometry.aligned.2,Or.inr (Or.inl ?_)⟩
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  have offset : wordAt (bytes a s) p.request = input a := by
    simpa [input,refOffset] using input_read e.geometry h.writes 0 (by decide)
  have rd := one_load8 (src := 11) (dst := 8) e uv (by decide) (by decide) (by decide)
    p.request arg 0 rfl p.request (by change p.request + 0 = _; simp) grant
  have value : mappedBytes (mapping a u) p.request 8 = input a :=
    (mappedWord e.geometry.inputValid (show bytes a u = bytes a s from rfl)).trans offset
  dsimp only at rd
  rw [value] at rd
  let v := regStep l.actualEntry 24 u 8 (input a)
  have vv : At (a := a) l v 26 := rd.2
  have add := one_add (lhs := 8) (rhs := 9) (dst := 8) e vv (by decide) (by decide)
    (by decide) (by decide) (input a) p.state (word_set (by decide) _) (regStep_keeps st (by decide) (by decide) (by decide)) rfl
  dsimp only at add
  rw [BitVec.add_comm (input a) p.state] at add
  let t := regStep l.actualEntry 26 v 8 (frameRef a)
  have done : At (a := a) l t 28 := add.2
  have x11 : u.regs.get? .x11 = some p.request := arg
  have obs : observe (address l.actualEntry 24) 24 u = event p 24 [(.read,p.request,8)] := by
    unfold event
    rw [base]
    simp [observe,reg,x11]
  refine ⟨t,?_,⟨(regStep_keeps (regStep_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)),done.frame,h.spills,h.writes.weaken fun _ => Or.inr⟩,
    by rw [buffer_entry e]; exact done.pc,(regStep_keeps (regStep_keeps (regStep_keeps h.state (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)),(regStep_keeps (regStep_keeps arg (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)),(regStep_keeps (regStep_keeps st (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)),
    word_set (by decide) _,h.scratch.regStep.regStep.regStep,h.writes⟩
  have path := m.1.append (rd.1.append add.1)
  rw [obs] at path
  unfold locateTrace
  rw [show (buffers a).entry = l.actualEntry from base]
  change Steps l.actualEntry [event p 22,event p 24 [(.read,p.request,8)],event p 26] s t
  unfold event at path ⊢
  rw [base] at path ⊢
  exact path

end Quic.RefAcked.RISCV64
