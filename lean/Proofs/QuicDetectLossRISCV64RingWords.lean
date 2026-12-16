import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64EmptyRing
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

structure RingWords (a : Invocation) (s : RAMMachine) : Prop extends Initialized a s 176 where
  capacity : HasWord s 5 (BitVec.ofNat 64 a.input.ring.capacity)
  ringBase : HasWord s 6 (BitVec.ofNat 64 a.input.ring.base)

def ringWordsTrace (p : Buffers) (c : Address) :=
  [event p 160,event p 164 [(.read,c+2200,8)],event p 168,event p 172 [(.read,c+2192,8)]]

theorem ringWords_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (h : Initialized a s 160) :
    ∃ t, Steps (buffers a).entry (ringWordsTrace (buffers a) (connection a)) s t ∧ RingWords a t := by
  let p := buffers a
  have pc : At (a := a) l s 160 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have conn0 : HasWord s 9 (connection a) := h.connPtr
  have ad0 := one_addi (src := 9) (dst := 31) e pc (by decide) (by decide) (by decide)
    (connection a) conn0 2047 rfl
  let u := regStep l.actualEntry 160 s 31 (connection a+2047)
  have cu : At (a := a) l u 164 := ad0.2
  have f0 : Field p (connection a+2200) (a.input.c+2200) := a.input.connField 2200 (by decide) (by decide)
  have scope0 : canRead p (connection a+2200) 8 :=
    ⟨by decide,f0.aligned e.geometry,.inl (f0.area e.geometry)⟩
  have ptr0 : HasWord u 31 (connection a+2047) := word_set (by decide) _
  have rd0 := one_load8 (src := 31) (dst := 5) e cu (by decide) (by decide) (by decide)
    (connection a+2047) ptr0 153 rfl (connection a+2200) (by rw [BitVec.add_assoc];rfl) scope0
  have val0 : mappedBytes (mapping a u) (connection a+2200) 8 = BitVec.ofNat 64 a.input.ring.capacity :=
    (prior_word (s := u) h.view e f0).trans (a.input.ringCap valid ne)
  dsimp only at rd0
  rw [val0] at rd0
  let v := regStep l.actualEntry 164 u 5 (BitVec.ofNat 64 a.input.ring.capacity)
  have cv : At (a := a) l v 168 := rd0.2
  have conn1 : HasWord v 9 (connection a) := regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have ad1 := one_addi (src := 9) (dst := 31) e cv (by decide) (by decide) (by decide)
    (connection a) conn1 2047 rfl
  let w := regStep l.actualEntry 168 v 31 (connection a+2047)
  have cw : At (a := a) l w 172 := ad1.2
  have f1 : Field p (connection a+2192) (a.input.c+2192) := a.input.connField 2192 (by decide) (by decide)
  have scope1 : canRead p (connection a+2192) 8 :=
    ⟨by decide,f1.aligned e.geometry,.inl (f1.area e.geometry)⟩
  have ptr1 : HasWord w 31 (connection a+2047) := word_set (by decide) _
  have rd1 := one_load8 (src := 31) (dst := 6) e cw (by decide) (by decide) (by decide)
    (connection a+2047) ptr1 145 rfl (connection a+2192) (by rw [BitVec.add_assoc];rfl) scope1
  have val1 : mappedBytes (mapping a w) (connection a+2192) 8 = BitVec.ofNat 64 a.input.ring.base :=
    (prior_word (s := w) h.view e f1).trans (a.input.ringBase valid ne)
  dsimp only at rd1
  rw [val1] at rd1
  let t := regStep l.actualEntry 172 w 6 (BitVec.ofNat 64 a.input.ring.base)
  have ct : At (a := a) l t 176 := rd1.2
  have x : u.regs.get? .x31 = some (connection a+2047) := ptr0
  have y : w.regs.get? .x31 = some (connection a+2047) := ptr1
  have prev : HasWord v 5 (BitVec.ofNat 64 a.input.ring.capacity) := word_set (by decide) _
  refine ⟨t,?_,⟨⟨⟨regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact ct.pc,
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep.regStep.regStep,
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),h.view,
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),h.seeds⟩,
    regStep_keeps (regStep_keeps (prev) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),word_set (by decide) _⟩
  unfold ringWordsTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,y,Option.getD_some,List.cons_append,List.nil_append,
    BitVec.add_assoc,show (2047 : Address)+153 = 2200 by decide,show (2047 : Address)+145 = 2192 by decide]
    using ad0.1.append (rd0.1.append (ad1.1.append rd1.1))

end Quic.DetectLoss.Machine.RISCV64
