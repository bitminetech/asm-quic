import Proofs.QuicReseedARM64At
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Quic.MessageHash.ARM64 (writable)
variable {k n : Nat} {o v : Address}

theorem At.write (h : At s t base k n) (e : Entry base delta s)
    (hi : n < 11) : t.mem.canWrite (slotAddr (block s) n) 8 = true :=
  (writable h.data.rights _ _).trans (e.stageW n hi)

theorem At.put (h : At s t base k n) (hi : n < 11) (addr : t.sp + o = slotAddr (block s) n)
    (eq : reg t 9 = packed s n) :
    At s (putWord t o) base (k+1) (n+1) := by
  refine ⟨h.next,h.live,h.sp,h.keyEq,h.entropyEq,?_⟩
  change Staged s (t.mem.write64 (t.sp+o) (reg t 9)) (n+1)
  rw [addr]
  exact h.data.push hi eq

def headerLog (base sp : Address) : List Event :=
  [⟨base+32,4,[]⟩,⟨base+36,4,[(.write,sp,8)]⟩,⟨base+40,4,[]⟩,
    ⟨base+44,4,[(.write,sp+8,8)]⟩,⟨base+48,4,[]⟩,⟨base+52,4,[(.write,sp+16,8)]⟩]

theorem headerPath (e : Entry base delta s) (h8 : At s t base 8 0) :
    ∃ u, Path base delta t (headerLog base (block s)) u ∧ At s u base 14 3 := by
  let t8 := t
  have p8 := h8.run e (by decide) (dec8 e) (op8_eq _ _)
  let t9 := op8 t8
  have h9 : At s t9 base 9 0 := ⟨h8.next,h8.live,h8.sp,h8.keyEq,h8.entropyEq,h8.data⟩
  have ad9 : t9.sp + 0 = slotAddr (block s) 0 := by rw [h9.sp];rfl
  have p9 := h9.run e (by decide) (dec9 e)
    (putWord_eq _ _ _ (h9.align e) (by rw [ad9]; exact h9.write e (by decide)))
  let t10 := putWord t9 0
  have h10 : At s t10 base 10 1 := h9.put (by decide) ad9 rfl
  simp only [observe,h8.pc] at p8
  simp only [observe,h9.pc,h9.sp] at p9
  have p10 := h10.run e (by decide) (dec10 e) (op10_eq _ _)
  let t11 := op10 t10
  have h11 : At s t11 base 11 1 := ⟨h10.next,h10.live,h10.sp,h10.keyEq,h10.entropyEq,h10.data⟩
  have ad11 : t11.sp + 8 = slotAddr (block s) 1 := by rw [h11.sp];rfl
  have p11 := h11.run e (by decide) (dec11 e)
    (putWord_eq _ _ _ (h11.align e) (by rw [ad11]; exact h11.write e (by decide)))
  let t12 := putWord t11 8
  have h12 : At s t12 base 12 2 := h11.put (by decide) ad11 rfl
  simp only [observe,h10.pc] at p10
  simp only [observe,h11.pc,h11.sp] at p11
  have p12 := h12.run e (by decide) (dec12 e) (op12_eq _ _)
  let t13 := op12 t12
  have h13 : At s t13 base 13 2 := ⟨h12.next,h12.live,h12.sp,h12.keyEq,h12.entropyEq,h12.data⟩
  have ad13 : t13.sp + 16 = slotAddr (block s) 2 := by rw [h13.sp];rfl
  have p13 := h13.run e (by decide) (dec13 e)
    (putWord_eq _ _ _ (h13.align e) (by rw [ad13]; exact h13.write e (by decide)))
  let t14 := putWord t13 16
  have h14 : At s t14 base 14 3 := h13.put (by decide) ad13 rfl
  simp only [observe,h12.pc] at p12
  simp only [observe,h13.pc,h13.sp] at p13
  exact ⟨_,p8.trans (p9.trans (p10.trans (p11.trans (p12.trans p13)))),h14⟩

theorem At.loaded (h : At s t base k n) (a : Address) :
    At s (getPair t a) base (k+1) n :=
  ⟨h.next,h.live,h.sp,h.keyEq,h.entropyEq,h.data⟩

theorem At.pair (h : At s t base k n) (hi : n+1 < 11)
    (first : t.sp + o = slotAddr (block s) n)
    (second : t.sp + o + 8 = slotAddr (block s) (n+1))
    (x : reg t 9 = packed s n) (y : reg t 10 = packed s (n+1)) :
    At s (putPair t o) base (k+1) (n+2) := by
  refine ⟨h.next,h.live,h.sp,h.keyEq,h.entropyEq,?_⟩
  change Staged s ((t.mem.write64 (t.sp+o) (reg t 9)).write64 (t.sp+o+8) (reg t 10)) (n+2)
  rw [second,first]
  exact (h.data.push (by omega) x).push hi y

end Quic.Reseed.ARM64
