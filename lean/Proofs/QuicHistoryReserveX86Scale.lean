import Proofs.QuicLayoutX86Publish
import Proofs.QuicHistoryReserveScale
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86AllocTail

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

open Quic.Layout.X86_64 (imulRegs imulFacts)

private theorem lowMultiply (a b : Address) (ra : a.toNat < 2^63) (rb : b.toNat < 2^63)
    (product : a.toNat * b.toNat < 2^64) :
    (Value.imulPair .q a b).1 = a * b := by
  have sign (v : Address) (bounded : v.toNat < 2^63) : Value.msb .q v = false := by
    apply Bool.eq_false_iff.mpr
    intro bit
    have n : v.toNat.testBit 63 = true := by
      simpa only [Value.msb, Size.bits, show 64 - 1 = 63 by decide, BitVec.getLsbD] using bit
    rw [Nat.testBit_lt_two_pow bounded] at n
    cases n
  have signed (v : Address) (bound : v.toNat < 2^63) : Value.sval .q v = (v.toNat : Int) := by
    have mask : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [Value.sval, sign v bound, Value.uval, Value.trunc, Size.mask, mask]
  have wide : (a.toNat * b.toNat : Int) < 2^128 := by
    have small : (a.toNat * b.toNat : Int) < 2^64 := by exact_mod_cast product
    omega
  unfold Value.imulPair
  rw [signed a ra, signed b rb]
  have positive : (0 : Int) ≤ (a.toNat : Int) * (b.toNat : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  simp only [Size.bits]
  rw [show (2 : Int) ^ (2 * 64) = 2 ^ 128 by decide]
  rw [Int.emod_eq_of_lt positive wide]
  simp only [← Int.natCast_mul, Int.toNat_natCast, Nat.mod_eq_of_lt product]
  exact (BitVec.ofNat_mul _ _).trans (by simp [BitVec.ofNat_toNat, BitVec.setWidth_eq])

def scaled (s : Cpu) := step ⟨.imulr .q .rdi (.reg .rdi) (some 24),4⟩ s

theorem scaleRequest (h : At c c.d.a.readByte 250 s)
    (n : s.regs.rdi = BitVec.ofNat 64 (c.d.key.g.slots+c.d.key.g.count))
    (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes) :
    Route c s [cpu c.d.key 250 4 none none] (scaled s) ∧
    At c c.d.a.readByte 254 (scaled s) ∧
    (scaled s).regs = {s.regs with rdi := BitVec.ofNat 64 (requestBytes c.d.a)} ∧
    (scaled s).mem = s.mem := by
  have bound := requestBound c.d.l small
  have req : 24*(c.d.key.g.slots+c.d.key.g.count) = requestBytes c.d.a := publicRequest c.d.l
  have lt : s.regs.rdi.toNat = c.d.key.g.slots+c.d.key.g.count := by
    rw [n,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have val : (Value.imulPair .q s.regs.rdi 24).1 = BitVec.ofNat 64 (requestBytes c.d.a) := by
    rw [lowMultiply _ _ (by omega) (by decide) (by change s.regs.rdi.toNat*24 < 2^64;omega),n,scaleBytes]
  have regs : (scaled s).regs = {s.regs with rdi := BitVec.ofNat 64 (requestBytes c.d.a)} := by
    unfold scaled
    rw [imulRegs _ _ _ _ _ h.1.live,show s.regs.get .rdi = s.regs.rdi from rfl,val];rfl
  obtain ⟨mem,live,pc,ambient⟩ := imulFacts s .rdi .rdi 24 4 h.1.live
  change (scaled s).mem = s.mem at mem
  refine ⟨tick (i := 64) (op := ⟨.imulr .q .rdi (.reg .rdi) (some 24),4⟩)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ rfl,
    ⟨⟨?_,?_,?_,live,?_,?_⟩,?_⟩,regs,mem⟩
  · change (s.rip,4,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · unfold View;rw [mem];exact h.1.view
  · rw [mem];exact h.1.code
  · unfold Frame;rw [mem];exact h.1.frame
  · rw [regs];exact h.1.sp
  · apply Eq.trans _ h.1.ambient
    simp only [Quic.Layout.X86_64.ambient,Prod.mk.injEq] at ambient
    simp only [HeapFree.X86_64.ambient,scaled,Prod.mk.injEq]
    exact ⟨ambient.2.2.2.2.2,ambient.1,ambient.2.1,ambient.2.2.1,ambient.2.2.2.1,ambient.2.2.2.2.1⟩
  · unfold scaled
    rw [pc,h.2];exact offPlus _ 250 4


end Quic.HistoryReserve.X86_64
