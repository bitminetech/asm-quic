import Proofs.QuicRecordGoneRISCV64Store
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def conn (a : Invocation) := connWord (bytes a a.initial) (buffers a)
def record (a : Invocation) := recordWord (bytes a a.initial) (buffers a)
def acked (a : Invocation) := ackWord (bytes a a.initial) (buffers a)
def connection (a : Invocation) := ptrConn (bytes a a.initial) (buffers a)
def recordPtr (a : Invocation) := ptrRecord (bytes a a.initial) (buffers a)
def input (a : Invocation) := requestBytes (bytes a a.initial) (buffers a)
def req (a : Invocation) := request (input a)
def packed (a : Invocation) := RangesAdd.readWord (arena a a.initial) ((req a).record+16)

theorem record_ptr (a : Invocation) :
    recordPtr a + 16 = (buffers a).state + BitVec.ofNat 64 ((req a).record+16) :=
  (a.input.recordField 16 (by decide) (by decide)).pos

structure Located (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry 44)
  base : HasWord s 25 ((buffers a).state)
  recPtr : HasWord s 18 (recordPtr a)
  connPtr : HasWord s 9 (connection a)
  ack : HasWord s 19 (acked a)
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
  [event p 28,event p 30 [(.read,p.request,8)],event p 32 [(.read,p.request+8,8)],
   event p 36 [(.read,p.request+16,8)],event p 40,event p 42]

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
    · simpa using inside_offset e.geometry.inputValid (show 0 + 8 ≤ 24 by decide) (by decide : 0 < 8)
  have read1 := one_load8 (src := 11) (dst := 9) e pc0 (by decide) (by decide) (by decide)
    p.request arg0 0 rfl p.request (by change p.request + 0 = _;simp) grant1
  have data1 : wordAt (bytes a s) p.request = conn a := by
    simpa [conn,connWord] using input_read e.geometry h.writes 0 (by decide)
  have value1 : mappedBytes (mapping a s0) p.request 8 = conn a :=
    (mappedWord (by
      have bound : p.request.toNat + 24 ≤ 2^64 := e.geometry.inputValid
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
  have nat2 : (p.request + 8).toNat = p.request.toNat + 8 :=
    offset_nat e.geometry.inputValid (show 8 + 8 ≤ 24 by decide) (by decide : 0 < 8)
  have grant2 : canRead p (p.request + 8) 8 := by
    refine ⟨by decide,?_,Or.inr (Or.inl ?_)⟩
    · have aligned : p.request.toNat % 8 = 0 := e.geometry.aligned.2
      rw [nat2]; omega
    · exact inside_offset e.geometry.inputValid (show 8 + 8 ≤ 24 by decide) (by decide : 0 < 8)
  have read2 := one_load8 (src := 11) (dst := 18) e pc1 (by decide) (by decide) (by decide)
    p.request arg1 8 rfl (p.request + 8) rfl grant2
  have data2 : wordAt (bytes a s) (p.request + 8) = record a := by
    simpa [record,recordWord] using input_read e.geometry h.writes 8 (by decide)
  have value2 : mappedBytes (mapping a s1) (p.request + 8) 8 = record a :=
    (mappedWord (by
      have bound : p.request.toNat + 24 ≤ 2^64 := e.geometry.inputValid
      change (p.request + 8).toNat + 8 ≤ 2^64
      omega) (show bytes a s1 = bytes a s from rfl)).trans data2
  dsimp only at read2
  rw [value2] at read2
  let s2 := regStep l.actualEntry 32 s1 18 (record a)
  have pc2 : At (a := a) l s2 36 := read2.2
  have dst2 : HasWord s2 18 (record a) := word_set (by decide) _
  have obs2 : observe (address l.actualEntry 32) 32 s1 = event p 32 [(.read,(p.request + 8),8)] := by
    have x : s1.regs.get? .x11 = some p.request := arg1
    unfold event
    rw [base]
    simp [observe,reg,x]
  have arg2 : HasWord s2 11 p.request := regStep_keeps (arg1) (by decide) (by decide) (by decide)
  have nat3 : (p.request + 16).toNat = p.request.toNat + 16 :=
    offset_nat e.geometry.inputValid (show 16 + 8 ≤ 24 by decide) (by decide : 0 < 8)
  have grant3 : canRead p (p.request + 16) 8 := by
    refine ⟨by decide,?_,Or.inr (Or.inl ?_)⟩
    · have aligned : p.request.toNat % 8 = 0 := e.geometry.aligned.2
      rw [nat3]; omega
    · exact inside_offset e.geometry.inputValid (show 16 + 8 ≤ 24 by decide) (by decide : 0 < 8)
  have read3 := one_load8 (src := 11) (dst := 19) e pc2 (by decide) (by decide) (by decide)
    p.request arg2 16 rfl (p.request + 16) rfl grant3
  have data3 : wordAt (bytes a s) (p.request + 16) = acked a := by
    simpa [acked,ackWord] using input_read e.geometry h.writes 16 (by decide)
  have value3 : mappedBytes (mapping a s2) (p.request + 16) 8 = acked a :=
    (mappedWord (by
      have bound : p.request.toNat + 24 ≤ 2^64 := e.geometry.inputValid
      change (p.request + 16).toNat + 8 ≤ 2^64
      omega) (show bytes a s2 = bytes a s from rfl)).trans data3
  dsimp only at read3
  rw [value3] at read3
  let s3 := regStep l.actualEntry 36 s2 19 (acked a)
  have pc3 : At (a := a) l s3 40 := read3.2
  have dst3 : HasWord s3 19 (acked a) := word_set (by decide) _
  have obs3 : observe (address l.actualEntry 36) 36 s2 = event p 36 [(.read,(p.request + 16),8)] := by
    have x : s2.regs.get? .x11 = some p.request := arg2
    unfold event
    rw [base]
    simp [observe,reg,x]
  have b3 : HasWord s3 25 p.state := regStep_keeps (regStep_keeps (regStep_keeps (st) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have old : HasWord s3 9 (conn a) := regStep_keeps (regStep_keeps (dst1) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have add := one_add (lhs := 9) (rhs := 25) (dst := 9) e pc3 (by decide) (by decide)
    (by decide) (by decide) (conn a) p.state old b3 rfl
  dsimp only at add
  rw [BitVec.add_comm (conn a) p.state] at add
  let s4 := regStep l.actualEntry 40 s3 9 (connection a)
  have pc4 : At (a := a) l s4 42 := add.2
  have b4 : HasWord s4 25 p.state := regStep_keeps (b3) (by decide) (by decide) (by decide)
  have rec4 : HasWord s4 18 (record a) := regStep_keeps (regStep_keeps (dst2) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have form := one_add (lhs := 18) (rhs := 25) (dst := 18) e pc4 (by decide) (by decide)
    (by decide) (by decide) (record a) p.state rec4 b4 rfl
  dsimp only at form
  rw [BitVec.add_comm (record a) p.state] at form
  let t := regStep l.actualEntry 42 s4 18 (recordPtr a)
  have pc5 : At (a := a) l t 44 := form.2
  have sp3 : HasWord s3 2 (frame p) := regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have sp5 : HasWord t 2 (frame p) := regStep_keeps (regStep_keeps (sp3) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have c4 : HasWord s4 9 (connection a) := word_set (by decide) _
  refine ⟨t,?_,⟨sp5,pc5.frame,h.spills,h.writes.weaken fun _ => Or.inr⟩,
    by rw [buffer_entry e]; exact pc5.pc,regStep_keeps (b4) (by decide) (by decide) (by decide),word_set (by decide) _,
    regStep_keeps (c4) (by decide) (by decide) (by decide),regStep_keeps (regStep_keeps (dst3) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep.regStep.regStep.regStep.regStep,h.view e⟩
  have path := m.1.append (read1.1.append (read2.1.append (read3.1.append (add.1.append form.1))))
  rw [obs1,obs2,obs3] at path
  unfold locateTrace
  rw [show (buffers a).entry = l.actualEntry from base]
  change Steps l.actualEntry (locateTrace p) s t
  unfold locateTrace
  unfold event at path ⊢
  rw [base] at path ⊢
  exact path

end Quic.RecordGone.RISCV64