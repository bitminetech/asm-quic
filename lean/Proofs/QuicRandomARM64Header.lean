import Proofs.QuicRandomARM64Stage
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Quic.MessageHash.ARM64 (writable)
variable {z : State} {k n : Nat} {o v : Address}

theorem At.write (h : At s z t base k n) (e : Entry base delta s)
    (hi : n < 8) : t.mem.canWrite (slotAddr (buf s) n) 8 = true :=
  (writable h.data.rights _ _).trans (e.stageW n hi)

theorem At.put (h : At s z t base k n) (hi : n < 8) (addr : t.sp + o = slotAddr (buf s) n)
    (eq : reg t 9 = packed s z n) :
    At s z (putWord t o) base (k+1) (n+1) := by
  refine ⟨h.next,h.live,h.sp,h.keyEq,h.cursor,h.remaining,h.prev,?_⟩
  change Staged s z (t.mem.write64 (t.sp+o) (reg t 9)) (n+1)
  rw [addr]
  exact h.data.push hi eq

def headerLog (base sp : Address) : List Event :=
  [⟨base+44,4,[]⟩,⟨base+48,4,[(.write,sp,8)]⟩,⟨base+52,4,[]⟩,
    ⟨base+56,4,[(.write,sp+8,8)]⟩,⟨base+60,4,[]⟩,⟨base+64,4,[(.write,sp+16,8)]⟩]

theorem headerPath (e : Entry base delta s) (h11 : At s z t base 11 0) :
    ∃ u, Path base delta t (headerLog base (buf s)) u ∧ At s z u base 17 3 := by
  let t11 := t
  have p11 := h11.run e (by decide) (dec11 e) (op11_eq _ _)
  let t12 := op11 t11
  have h12 : At s z t12 base 12 0 := ⟨h11.next,h11.live,h11.sp,h11.keyEq,h11.cursor,h11.remaining,h11.prev,h11.data⟩
  have ad12 : t12.sp + 0 = slotAddr (buf s) 0 := by rw [h12.sp];rfl
  have p12 := h12.run e (by decide) (dec12 e)
    (putWord_eq _ _ _ (h12.align e) (by rw [ad12]; exact h12.write e (by decide)))
  let t13 := putWord t12 0
  have h13 : At s z t13 base 13 1 := h12.put (by decide) ad12 rfl
  simp only [observe,h12.sp] at p12
  have p13 := h13.run e (by decide) (dec13 e) (op13_eq _ _)
  let t14 := op13 t13
  have h14 : At s z t14 base 14 1 := ⟨h13.next,h13.live,h13.sp,h13.keyEq,h13.cursor,h13.remaining,h13.prev,h13.data⟩
  have ad14 : t14.sp + 8 = slotAddr (buf s) 1 := by rw [h14.sp];rfl
  have p14 := h14.run e (by decide) (dec14 e)
    (putWord_eq _ _ _ (h14.align e) (by rw [ad14]; exact h14.write e (by decide)))
  let t15 := putWord t14 8
  have h15 : At s z t15 base 15 2 := h14.put (by decide) ad14 rfl
  simp only [observe,h14.sp] at p14
  have p15 := h15.run e (by decide) (dec15 e) (op15_eq _ _)
  let t16 := op15 t15
  have h16 : At s z t16 base 16 2 := ⟨h15.next,h15.live,h15.sp,h15.keyEq,h15.cursor,h15.remaining,h15.prev,h15.data⟩
  have ad16 : t16.sp + 16 = slotAddr (buf s) 2 := by rw [h16.sp];rfl
  have p16 := h16.run e (by decide) (dec16 e)
    (putWord_eq _ _ _ (h16.align e) (by rw [ad16]; exact h16.write e (by decide)))
  let t17 := putWord t16 16
  have h17 : At s z t17 base 17 3 := h16.put (by decide) ad16 rfl
  simp only [observe,h16.sp] at p16
  exact ⟨_,p11.trans (p12.trans (p13.trans (p14.trans (p15.trans p16)))),h17⟩

theorem At.loaded (h : At s z t base k n) (a : Address) :
    At s z (getPair t a) base (k+1) n :=
  ⟨h.next,h.live,h.sp,h.keyEq,h.cursor,h.remaining,h.prev,h.data⟩

theorem At.pair (h : At s z t base k n) (hi : n+1 < 8)
    (first : t.sp + o = slotAddr (buf s) n)
    (second : t.sp + o + 8 = slotAddr (buf s) (n+1))
    (x : reg t 9 = packed s z n) (y : reg t 10 = packed s z (n+1)) :
    At s z (putPair t o) base (k+1) (n+2) := by
  refine ⟨h.next,h.live,h.sp,h.keyEq,h.cursor,h.remaining,h.prev,?_⟩
  change Staged s z ((t.mem.write64 (t.sp+o) (reg t 9)).write64 (t.sp+o+8) (reg t 10)) (n+2)
  rw [second,first]
  exact (h.data.push (by omega) x).push hi y

end Quic.Random.ARM64
