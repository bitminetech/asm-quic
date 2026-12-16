import Proofs.QuicDetectLossRISCV64Clock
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

def measureTrace (p : Buffers) (c : Address) :=
  [event p 78,event p 82 [(.read,c+2256,8)],event p 86,event p 90 [(.read,c+2272,8)]]

theorem measure_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : ClockState a s 78) :
    ∃ t, Steps (buffers a).entry (measureTrace (buffers a) (connection a)) s t ∧ Measured a t := by
  let p := buffers a
  have pc : At (a := a) l s 78 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have conn0 : HasWord s 9 (connection a) := h.connPtr
  have ad0 := one_addi (src := 9) (dst := 31) e pc (by decide) (by decide) (by decide)
    (connection a) conn0 2047 rfl
  let u := regStep l.actualEntry 78 s 31 (connection a+2047)
  have cu : At (a := a) l u 82 := ad0.2
  have f0 : Field p (connection a+2256) (a.input.c+2256) := a.input.connField 2256 (by decide) (by decide)
  have scope0 : canRead p (connection a+2256) 8 :=
    ⟨by decide,f0.aligned e.geometry,.inl (f0.area e.geometry)⟩
  have ptr0 : HasWord u 31 (connection a+2047) := word_set (by decide) _
  have rd0 := one_load8 (src := 31) (dst := 5) e cu (by decide) (by decide) (by decide)
    (connection a+2047) ptr0 209 rfl (connection a+2256) (by rw [BitVec.add_assoc];rfl) scope0
  have val0 : mappedBytes (mapping a u) (connection a+2256) 8 = latestW a.input.x :=
    (prior_word (s := u) h.view e f0).trans (a.input.latest valid)
  dsimp only at rd0
  rw [val0] at rd0
  let v := regStep l.actualEntry 82 u 5 (latestW a.input.x)
  have cv : At (a := a) l v 86 := rd0.2
  have conn1 : HasWord v 9 (connection a) := regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have ad1 := one_addi (src := 9) (dst := 31) e cv (by decide) (by decide) (by decide)
    (connection a) conn1 2047 rfl
  let w := regStep l.actualEntry 86 v 31 (connection a+2047)
  have cw : At (a := a) l w 90 := ad1.2
  have f1 : Field p (connection a+2272) (a.input.c+2272) := a.input.connField 2272 (by decide) (by decide)
  have scope1 : canRead p (connection a+2272) 8 :=
    ⟨by decide,f1.aligned e.geometry,.inl (f1.area e.geometry)⟩
  have ptr1 : HasWord w 31 (connection a+2047) := word_set (by decide) _
  have rd1 := one_load8 (src := 31) (dst := 6) e cw (by decide) (by decide) (by decide)
    (connection a+2047) ptr1 225 rfl (connection a+2272) (by rw [BitVec.add_assoc];rfl) scope1
  have val1 : mappedBytes (mapping a w) (connection a+2272) 8 = smoothW a.input.x :=
    (prior_word (s := w) h.view e f1).trans (a.input.smooth valid)
  dsimp only at rd1
  rw [val1] at rd1
  let t := regStep l.actualEntry 90 w 6 (smoothW a.input.x)
  have ct : At (a := a) l t 94 := rd1.2
  have x : u.regs.get? .x31 = some (connection a+2047) := ptr0
  have y : w.regs.get? .x31 = some (connection a+2047) := ptr1
  have prev : HasWord v 5 (latestW a.input.x) := word_set (by decide) _
  refine ⟨t,?_,⟨⟨regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact ct.pc,
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep.regStep.regStep,
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),h.view,
    regStep_keeps (regStep_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,
    regStep_keeps (regStep_keeps (prev) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),word_set (by decide) _⟩
  unfold measureTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,y,Option.getD_some,List.cons_append,List.nil_append,
    BitVec.add_assoc,show (2047 : Address)+209 = 2256 by decide,show (2047 : Address)+225 = 2272 by decide]
    using ad0.1.append (rd0.1.append (ad1.1.append rd1.1))

end Quic.DetectLoss.Machine.RISCV64
