import Proofs.QuicRandomRISCV64Emit


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len : Nat} {next v x y : Address}

theorem subtract {a b : Nat} (fit : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a-b) := by
  have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel fit)
  rw [BitVec.ofNat_add] at eq
  rw [← eq,BitVec.add_sub_cancel]

theorem Live.other (h : Live p base s z t pc off m k) (pos : At p base s (set t next j v) pc2)
    (small : 5 ≤ j) (lt : j ≤ 18) :
    Live p base s z (set t next j v) pc2 off m k := by
  have all : ∀ r : Fin 19, 5 ≤ r.val → xreg 2 ≠ xreg r.val ∧ xreg 25 ≠ xreg r.val ∧
      xreg 19 ≠ xreg r.val := by decide +kernel
  have ok := all ⟨j,by omega⟩ small
  exact h.setReg pos ok.1 ok.2.1 ok.2.2

def minLog (base : Address) (n : Nat) :=
  [quiet base 96,quiet base 100] ++ if 32 ≤ n then [] else [quiet base 104]

theorem minimum (e : Entry p base s perm) (h : Live p base s z t 96 off n 0)
    (cur : HasWord t 18 (cursor s off)) (small : n < 2^64) :
    ∃ u, Path base t (minLog base n) u ∧ Live p base s z u 106 off n 0 ∧
      HasWord u 18 (cursor s off) ∧ HasWord u 12 (BitVec.ofNat 64 (min 32 n)) := by
  obtain ⟨a,b⟩ := h.pos.addi e (zero t) (.inl rfl) 12 (valid 12 (by decide)) 32 site96
  have val : (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32#64 := by decide
  rw [val] at a b
  have h1 := h.other b (by decide) (by decide)
  obtain ⟨p2,g⟩ := b.branch (dest:=106) e h1.rem (.inr (valid 19 (by decide)))
    (written b (by decide)) (.inr (valid 12 (by decide))) .ge 6 site100
    (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,show 32 % 2^64 = 32 by decide] at p2 g
  by_cases large : 32 ≤ n
  · simp only [if_pos large,minLog,Nat.min_eq_left large] at p2 g ⊢
    exact ⟨_,a.trans p2,h1.jump g,(carried b cur (by decide)).jump,(written b (by decide)).jump⟩
  · simp only [if_neg large,minLog,Nat.min_eq_right (by omega : n ≤ 32)] at p2 g ⊢
    have h2 := h1.skip g
    obtain ⟨p3,c⟩ := g.addReg e (zero _) h2.rem (.inl rfl) (.inr (valid 19 (by decide)))
      12 (valid 12 (by decide)) site104
    rw [show (0 : Address) + BitVec.ofNat 64 n = BitVec.ofNat 64 n by simp] at p3 c
    exact ⟨_,a.trans (p2.trans p3),h2.other c (by decide) (by decide),
      carried c (carried b cur (by decide)).skip (by decide),written c (by decide)⟩

structure Selected (p : Placement) (base : Address) (s z t : RAMMachine) (off m len : Nat) : Prop where
  live : Live p base s z t 120 off m 0
  dest : HasWord t 10 (cursor s off)
  src : HasWord t 11 (digestPtr s)
  amount : rd p t (slot s 26) = BitVec.ofNat 64 len
  last : rd p t (slot s 27) = cursor s (off+len)

def selectLog (base : Address) (s : RAMMachine) :=
  [quiet base 106,quiet base 110,quiet base 112,access base 114 true (slot s 26),
   quiet base 116,access base 118 true (slot s 27)]

theorem selectChunk (e : Entry p base s perm) (h : Live p base s z t 106 off n 0)
    (cur : HasWord t 18 (cursor s off)) (amount : HasWord t 12 (BitVec.ofNat 64 len))
    (fit : len ≤ n) (bound : off ≤ size s) :
    ∃ u, Path base t (selectLog base s) u ∧ Selected p base s z u off (n-len) len := by
  obtain ⟨p1,a⟩ := h.pos.subReg e h.rem amount (.inr (valid 19 (by decide))) (.inr (valid 12 (by decide)))
    19 (valid 19 (by decide)) site106
  rw [subtract fit] at p1 a
  have h1 : Live p base s z _ 110 off (n-len) 0 :=
    ⟨a,h.sp.keep (by decide),h.bp.keep (by decide),written a (by decide),by
      repeat apply Native.initialized_put
      exact h.init,h.keep.same rfl⟩
  obtain ⟨p2,b⟩ := a.addReg e (zero _) (carried a cur (by decide)) (.inl rfl) (.inr (valid 18 (by decide)))
    10 (valid 10 (by decide)) site110
  rw [show (0 : Address) + cursor s off = cursor s off by simp] at p2 b
  have h2 := h1.other b (by decide) (by decide)
  obtain ⟨p3,c⟩ := b.addi e h2.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 176 site112
  have h3 := h2.other c (by decide) (by decide)
  have num := carried c (carried b (carried a amount (by decide)) (by decide)) (by decide)
  have dest := carried c (written b (by decide)) (by decide)
  obtain ⟨p4,d⟩ := c.store8 e h3.sp num (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide)))
    208 site114 (d:=slot s 26) rfl (slotGrant _ (by decide)) (slotAligned e (by decide))
  have h4 := h3.putSlot e d bound (by decide) (by decide)
  have seen : ∀ m, HasWord m 2 (stack s) → observe (offset base 114) 114 m =
      access base 114 true (slot s 26) := by
    intro m sp;simp only [observe,access,reg2 sp];rfl
  rw [seen _ h3.sp] at p4
  obtain ⟨p5,f⟩ := d.addReg e num.stored dest.stored (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide)))
    12 (valid 12 (by decide)) site116
  have sum : BitVec.ofNat 64 len + cursor s off = cursor s (off+len) := by
    rw [BitVec.add_comm,cursor,cursor,addOffset]
  rw [sum] at p5 f
  have h5 := h4.other f (by decide) (by decide)
  obtain ⟨p6,g⟩ := f.store8 e h5.sp (written f (by decide)) (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide)))
    216 site118 (d:=slot s 27) rfl (slotGrant _ (by decide)) (slotAligned e (by decide))
  have seen' : ∀ m, HasWord m 2 (stack s) → observe (offset base 118) 118 m =
      access base 118 true (slot s 27) := by
    intro m sp;simp only [observe,access,reg2 sp];rfl
  rw [seen' _ h5.sp] at p6
  refine ⟨_,p1.trans (p2.trans (p3.trans (p4.trans (p5.trans p6)))),h5.putSlot e g bound (by decide) (by decide),
    (carried f dest.stored (by decide)).stored,(carried f (written c (by decide)).stored (by decide)).stored,
    ?_,storedWord e (slotGrant s (by decide)) _⟩
  exact (slotOther e (i:=27) (j:=26) (by decide) (by decide) (by decide)).trans
    (storedWord e (slotGrant s (i:=26) (by decide)) (BitVec.ofNat 64 len))

end Quic.Random.RISCV64
