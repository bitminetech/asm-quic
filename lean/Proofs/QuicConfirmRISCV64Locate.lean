import Proofs.QuicConfirmRISCV64DiscardEffect
import Proofs.QuicConfirmPhase

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

def conn (a : Invocation) := connWord (bytes a a.initial) (buffers a)
def connection (a : Invocation) := ptrConn (bytes a a.initial) (buffers a)
def index (a : Invocation) := connIndex (bytes a a.initial) (buffers a)

structure Located (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 26
  base : HasWord s 10 (buffers a).state
  offset : HasWord s 9 (conn a)
  scratch : Scratch s
  savedBase : HasWord s 18 (buffers a).state
  view : View (buffers a) (arena a s) (arena a a.initial)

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
  [event p 22,event p 24 [(.read,p.request,8)]]

theorem locate_run (e : Loaded l a) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 22 := ⟨by rw [← base]; exact h.pc,h.fixed.1⟩
  let s0 := regStep l.actualEntry 22 s 18 p.state
  have m := move_reg (src := 10) (dst := 18) e pc (by decide) (by decide) (by decide)
    p.state h.state rfl
  have pc0 : At (a := a) l s0 24 := m.2
  have st : HasWord s0 18 p.state := word_set (by decide) _
  have arg0 : HasWord s0 11 p.request := regStep_keeps (h.arg) (by decide) (by decide) (by decide)
  have grant1 : canRead p p.request 8 := by
    refine ⟨by decide,?_,Or.inr (Or.inl ?_)⟩
    · have aligned : p.request.toNat % 8 = 0 := e.geometry.aligned.2
      exact aligned
    · simpa using inside_offset e.geometry.inputValid (show 0 + 8 ≤ 8 by decide) (by decide : 0 < 8)
  have read1 := one_load8 (src := 11) (dst := 9) e pc0 (by decide) (by decide) (by decide)
    p.request arg0 0 rfl p.request (by change p.request + 0 = _;simp) grant1
  have data1 : wordAt (bytes a s) p.request = conn a := by
    simpa [conn,connWord] using input_read e.geometry h.writes 0 (by decide)
  have value1 : mappedBytes (mapping a s0) p.request 8 = conn a :=
    (mappedWord (by
      have bound : p.request.toNat + 8 ≤ 2^64 := e.geometry.inputValid
      change p.request.toNat + 8 ≤ 2^64
      omega) (show bytes a s0 = bytes a s from rfl)).trans data1
  dsimp only at read1
  rw [value1] at read1
  let s1 := regStep l.actualEntry 24 s0 9 (conn a)
  have pc1 : At (a := a) l s1 26 := read1.2
  have dst1 : HasWord s1 9 (conn a) := word_set (by decide) _
  have obs1 : observe (address l.actualEntry 24) 24 s0 = event p 24 [(.read,p.request,8)] := by
    have x : s0.regs.get? .x11 = some p.request := arg0
    unfold event
    rw [base]
    simp [observe,reg,x]
  have trace : Steps p.entry (locateTrace p) s s1 := by
    unfold locateTrace
    rw [base,← obs1]
    unfold event;rw [base]
    exact m.1.append read1.1
  refine ⟨s1,trace,⟨regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),⟨pc1.frame,
    regStep_keeps (regStep_keeps (h.fixed.2.1) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.fixed.2.2.1) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (h.fixed.2.2.2) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,h.spills,
    h.writes.weaken fun _ => Or.inr⟩,?_,regStep_keeps (regStep_keeps (h.state) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),dst1,
    h.scratch.regStep.regStep,regStep_keeps st (by decide) (by decide) (by decide),h.view e⟩
  unfold AtSite
  rw [buffer_entry e];exact pc1.pc

end Quic.Confirm.Machine.RISCV64
