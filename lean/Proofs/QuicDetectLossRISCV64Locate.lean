import Proofs.QuicDetectLossRISCV64Store
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def conn (a : Invocation) := connWord (bytes a a.initial) (buffers a)
def space (a : Invocation) := spaceWord (bytes a a.initial) (buffers a)
def connection (a : Invocation) := ptrConn (bytes a a.initial) (buffers a)

structure Located (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry 38)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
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
  [event p 28,event p 30 [(.read,p.request,8)],event p 32,event p 34 [(.read,p.request+8,8)]]

theorem locate_run (e : Loaded l a) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 28 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let s0 := regStep l.actualEntry 28 s 25 p.state
  have m := move_reg (src := 10) (dst := 25) e pc (by decide) (by decide) (by decide)
    p.state h.state rfl
  have pc0 : At (a := a) l s0 30 := m.2
  have st : HasWord s0 25 p.state := word_set (by decide) _
  have arg0 : HasWord s0 11 p.request := regStep_keeps (h.arg) (by decide) (by decide) (by decide)
  have nat1 : p.request.toNat = p.request.toNat + 0 := rfl
  have grant1 : canRead p p.request 8 := by
    refine ⟨by decide,?_,Or.inr (Or.inl ?_)⟩
    · have aligned : p.request.toNat % 8 = 0 := e.geometry.aligned.2
      exact aligned
    · simpa using inside_offset e.geometry.inputValid (show 0 + 8 ≤ 16 by decide) (by decide : 0 < 8)
  have read1 := one_load8 (src := 11) (dst := 9) e pc0 (by decide) (by decide) (by decide)
    p.request arg0 0 rfl p.request (by change p.request + 0 = _;simp) grant1
  have data1 : wordAt (bytes a s) p.request = conn a := by
    simpa [conn,connWord] using input_read e.geometry h.writes 0 (by decide)
  have value1 : mappedBytes (mapping a s0) p.request 8 = conn a :=
    (mappedWord (by
      have bound : p.request.toNat + 16 ≤ 2^64 := e.geometry.inputValid
      change p.request.toNat + 8 ≤ 2^64
      omega) (show bytes a s0 = bytes a s from rfl)).trans data1
  dsimp only at read1
  rw [value1] at read1
  let s1 := regStep l.actualEntry 30 s0 9 (conn a)
  have pc1 : At (a := a) l s1 32 := read1.2
  have dst1 : HasWord s1 9 (conn a) := word_set (by decide) _
  have obs1 : observe (address l.actualEntry 30) 30 s0 = event p 30 [(.read,p.request,8)] := by
    have x : s0.regs.get? .x11 = some p.request := arg0
    unfold event
    rw [base]
    simp [observe,reg,x]
  have arg1 : HasWord s1 11 p.request := regStep_keeps (arg0) (by decide) (by decide) (by decide)
  have st1 : HasWord s1 25 p.state := regStep_keeps st (by decide) (by decide) (by decide)
  have add := one_add (lhs := 9) (rhs := 25) (dst := 9) e pc1 (by decide) (by decide)
    (by decide) (by decide) (conn a) p.state dst1 st1 rfl
  dsimp only at add
  rw [BitVec.add_comm (conn a) p.state] at add
  let u := regStep l.actualEntry 32 s1 9 (connection a)
  have pcU : At (a := a) l u 34 := add.2
  have arg2 : HasWord u 11 p.request := regStep_keeps (arg1) (by decide) (by decide) (by decide)
  have nat2 : (p.request + 8).toNat = p.request.toNat + 8 :=
    offset_nat e.geometry.inputValid (show 8 + 8 ≤ 16 by decide) (by decide : 0 < 8)
  have grant2 : canRead p (p.request + 8) 8 := by
    refine ⟨by decide,?_,Or.inr (Or.inl ?_)⟩
    · have aligned : p.request.toNat % 8 = 0 := e.geometry.aligned.2
      rw [nat2]; omega
    · exact inside_offset e.geometry.inputValid (show 8 + 8 ≤ 16 by decide) (by decide : 0 < 8)
  have read2 := one_load8 (src := 11) (dst := 18) e pcU (by decide) (by decide) (by decide)
    p.request arg2 8 rfl (p.request + 8) rfl grant2
  have data2 : wordAt (bytes a s) (p.request + 8) = space a := by
    simpa [space,spaceWord] using input_read e.geometry h.writes 8 (by decide)
  have value3 : mappedBytes (mapping a u) (p.request + 8) 8 = space a :=
    (mappedWord (by
      have bound : p.request.toNat + 16 ≤ 2^64 := e.geometry.inputValid
      change (p.request + 8).toNat + 8 ≤ 2^64
      omega) (show bytes a u = bytes a s from rfl)).trans data2
  dsimp only at read2
  rw [value3] at read2
  let s2 := regStep l.actualEntry 34 u 18 (space a)
  have pc2 : At (a := a) l s2 38 := read2.2
  have dst2 : HasWord s2 18 (space a) := word_set (by decide) _
  have obs2 : observe (address l.actualEntry 34) 34 u = event p 34 [(.read,(p.request + 8),8)] := by
    have x : u.regs.get? .x11 = some p.request := arg2
    unfold event
    rw [base]
    simp [observe,reg,x]
  have cu : HasWord u 9 (connection a) := word_set (by decide) _
  have bu : HasWord u 25 p.state := regStep_keeps st1 (by decide) (by decide) (by decide)
  have sp : HasWord s2 2 (frame p) := regStep_keeps (regStep_keeps (regStep_keeps
    (regStep_keeps h.sp (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  refine ⟨s2,?_,⟨sp,pc2.frame,h.spills,h.writes.weaken fun _ => Or.inr⟩,
    by rw [buffer_entry e]; exact pc2.pc,regStep_keeps bu (by decide) (by decide) (by decide),
    dst2,regStep_keeps cu (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep.regStep.regStep,h.view e⟩
  have path := m.1.append (read1.1.append (add.1.append read2.1))
  rw [obs1,obs2] at path
  change Steps p.entry (locateTrace p) s s2
  unfold locateTrace
  unfold event at path ⊢
  rw [base] at path ⊢
  exact path

end Quic.DetectLoss.Machine.RISCV64
