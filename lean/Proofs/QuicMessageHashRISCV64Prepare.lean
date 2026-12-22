import Proofs.QuicMessageHashAlignment
import Proofs.QuicMessageHashRISCV64Header

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HeapFree.RISCV64 (Condition)

theorem HasWord.value {k : Nat} (h : HasWord t k a) (eq : a = b) : HasWord t k b := eq ▸ h

structure Prepared (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  state : StateAt p base s t 76 4
  dst : HasWord t 10 (tls s+732)
  src : HasWord t 11 (tls s+616)
  size : mappedBytes (view p t) (slot s 14) 8 = 32

def prepareLog (base sp : Address) :=
  [quiet base 58,quiet base 62,quiet base 66,wr base 70 (sp+112) 8,
    quiet base 72,wr base 74 (sp+120) 8]

theorem prepare (e : Entry p base s perm) (h58 : StateAt p base s t 58 4) :
    ∃ u, Path base t (prepareLog base (stack s)) u ∧ Prepared p base s u := by
  obtain ⟨p58,a62⟩ := h58.pos.addi e h58.bp (.inr (valid 18 (by decide))) 10 (valid 10 (by decide)) 732 site58
  have h62 := h58.setReg a62 (by decide) (by decide)
  obtain ⟨p62,a66⟩ := h62.pos.addi e h62.bp (.inr (valid 18 (by decide))) 11 (valid 11 (by decide)) 616 site62
  have h66 := h62.setReg a66 (by decide) (by decide)
  obtain ⟨p66,a70⟩ := h66.pos.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 32 site66
  have h70 := h66.setReg a70 (by decide) (by decide)
  obtain ⟨p70,a72⟩ := h70.pos.store8 e h70.sp (written a70 (by decide))
    (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide))) 112 site70
    (d:=slot s 14) rfl (slotGrant s (by decide)) (slotAligned e (by decide))
  have h72 := h70.save e a72 (by decide) (by decide) (by decide)
  have dst := retained a72 (carried a70 (carried a66 (written a62 (by decide)) (by decide)) (by decide))
  have src := retained a72 (carried a70 (written a66 (by decide)) (by decide))
  obtain ⟨p72,a74⟩ := h72.pos.addReg e (retained a72 (written a70 (by decide))) dst
    (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site72
  have h74 := h72.setReg a74 (by decide) (by decide)
  obtain ⟨p74,a76⟩ := h74.pos.store8 e h74.sp (written a74 (by decide))
    (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide))) 120 site74
    (d:=slot s 15) rfl (slotGrant s (by decide)) (slotAligned e (by decide))
  have h76 := h74.save e a76 (by decide) (by decide) (by decide)
  simp only [observe,reg2 h70.sp] at p70
  simp only [observe,reg2 h74.sp] at p74
  refine ⟨_,p58.trans (p62.trans (p66.trans (p70.trans (p72.trans p74)))),h76,
    retained a76 (carried a74 dst (by decide)),retained a76 (carried a74 src (by decide)),?_⟩
  rw [slotOther e (by decide) (by decide) (by decide)]
  exact storedWord e (slotGrant s (by decide)) 32

structure CopyAt (p : Placement) (base : Address) (s t : RAMMachine) (k : Nat) : Prop where
  state : StateAt p base s t 122 (4+k)
  dst : HasWord t 10 (offset (tls s) (732+k))
  src : HasWord t 11 (offset (tls s) (616+k))
  size : HasWord t 12 (BitVec.ofNat 64 (32-k))

def checkLog (base sp : Address) :=
  [quiet base 76,quiet base 80,quiet base 82,rd base 94 (sp+112) 8,
    quiet base 96,quiet base 100,quiet base 102]

theorem checks (e : Entry p base s perm) (h : Prepared p base s t) :
    ∃ u, Path base t (checkLog base (stack s)) u ∧ CopyAt p base s u 0 := by
  have take : Condition.ne.holds (((tls s+732) ||| (tls s+616)) &&& 7) 0 = true :=
    decide_eq_true (nonzeroAlignment _)
  obtain ⟨p76,a80⟩ := h.state.pos.orReg e h.dst h.src (.inr (valid 10 (by decide)))
    (.inr (valid 11 (by decide))) 12 (valid 12 (by decide)) site76
  have h80 := h.state.setReg a80 (by decide) (by decide)
  obtain ⟨p80,a82⟩ := h80.pos.andi e (written a80 (by decide)) (valid 12 (by decide)) 7 site80
  have h82 := h80.setReg a82 (by decide) (by decide)
  have b82 := h82.pos.branch e (written a82 (by decide)) (valid 12 (by decide)) .ne 12 site82
    (dest:=94) (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  change Condition.ne.holds (((tls s+732) ||| (tls s+616)) &&& sign_extend (m:=64) (7 : BitVec 12)) 0 = true at take
  simp only [take,if_true] at b82
  obtain ⟨p82,a94⟩ := b82
  have h94 := h82.jump a94
  obtain ⟨p94,a96⟩ := h94.pos.load8 e h94.sp (.inr (valid 2 (by decide))) 12
    (valid 12 (by decide)) 112 site94 (d:=slot s 14) rfl
    (.inl ⟨rfl,14,by decide,rfl⟩) (slotAligned e (by decide))
  have h96 := h94.setReg a96 (by decide) (by decide)
  have dst := carried a96 ((carried a82 (carried a80 h.dst (by decide)) (by decide)).jump) (by decide)
  have src := carried a96 ((carried a82 (carried a80 h.src (by decide)) (by decide)).jump) (by decide)
  obtain ⟨p96,a100⟩ := h96.pos.orReg e dst src (.inr (valid 10 (by decide)))
    (.inr (valid 11 (by decide))) 13 (valid 13 (by decide)) site96
  have h100 := h96.setReg a100 (by decide) (by decide)
  obtain ⟨p100,a102⟩ := h100.pos.andi e (written a100 (by decide)) (valid 13 (by decide)) 7 site100
  have h102 := h100.setReg a102 (by decide) (by decide)
  have b102 := h102.pos.branch e (written a102 (by decide)) (valid 13 (by decide)) .ne 20 site102
    (dest:=122) (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [take,if_true] at b102
  obtain ⟨p102,a122⟩ := b102
  simp only [observe,reg2 h94.sp] at p94
  refine ⟨_,p76.trans (p80.trans (p82.trans (p94.trans (p96.trans (p100.trans p102))))),
    h102.jump a122,(carried a102 (carried a100 dst (by decide)) (by decide)).jump,
    (carried a102 (carried a100 src (by decide)) (by decide)).jump,?_⟩
  have sz := written a96 (by decide)
  have size := sz.value h.size
  exact (carried a102 (carried a100 size (by decide)) (by decide)).jump

end Quic.MessageHash.RISCV64
