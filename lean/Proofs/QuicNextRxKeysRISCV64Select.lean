import Proofs.QuicNextRxKeysRISCV64Ready
noncomputable section
namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}



open Quic.HeapFree.RISCV64 (Condition)
def selectLog (base ptr r : Address) :=
  [⟨offset base 28,fetchWidth (offset base 28) 28,[(.read,ptr,8)]⟩,quiet base 32,quiet base 36] ++
    if r = 0 then [quiet base 40] else []

theorem reg9 {a : Address} (h : HasWord t 9 a) : reg t .x9 = a := by
  change t.regs.get? .x9 = some a at h
  simp [reg,h]

theorem selectPath (e : Entry p base s perm) (h : Pushed p base s t 13) :
    ∃ u, Path base t (selectLog base (roleAt s) (role (pointers base s) (view p s).byteAt)) u ∧
      Held p s u ∧ same p s u ∧ At p base s u 44 ∧
      HasWord u 10 (source (pointers base s) (view p s).byteAt) := by
  obtain ⟨p1,a1⟩ := h.pos.load8 e h.owner (.inr (valid 9 (by decide))) 5 (valid 5 (by decide))
    16 site28 rfl (.inr (.inl ⟨rfl,rfl⟩)) e.roleAlign
  have event : observe (offset base 28) 28 t =
      ⟨offset base 28,fetchWidth (offset base 28) 28,[(.read,roleAt s,8)]⟩ := by
    rw [roleAt,← reg9 h.owner];rfl
  rw [event] at p1
  have mem : same p s t := fun a far => unchanged h.frame p a (e.stackAlias a far)
  let r := role (pointers base s) (view p s).byteAt
  have read : mappedBytes (view p t) (roleAt s) 8 = r := by
    refine Eq.trans ?_ (wordRead (view p s) (roleAt s))
    apply mapped_agrees
    intro i hi
    apply mem
    have g : Quic.ExpandLabel.Span (bottom s) 1824 (roleAt s) 8 :=
      Quic.DeriveKeys.slice (i:=16) e.inputs.connection (by decide) (by decide) (by decide)
    exact g.away hi
  change Path base t _ (set t (offset base 32) 5 (mappedBytes (view p t) (roleAt s) 8)) at p1
  change At p base s (set t (offset base 32) 5 (mappedBytes (view p t) (roleAt s) 8)) 32 at a1
  rw [read] at p1 a1
  obtain ⟨p2,a2⟩ := a1.addi e (h.owner.keep (by decide)) (.inr (valid 9 (by decide)))
    10 (valid 10 (by decide)) 1832 site32
  have val := carried a2 (written a1 (by decide)) (by decide)
  have ptr := written a2 (by decide)
  have sp := carried a2 (carried a1 h.sp (by decide)) (by decide)
  have owner := carried a2 (carried a1 h.owner (by decide)) (by decide)
  have fork := a2.branch (dest:=44) e val (.inr (valid 5 (by decide))) (zero _)
    (.inl rfl) .ne 8 site36 (by rw [offset,offset,BitVec.add_assoc];rfl) (by decide)
  unfold selectLog source
  by_cases z : r = 0
  · have test : Condition.holds .ne r 0 = false := by simp [Condition.holds,z]
    simp only [test,Bool.false_eq_true,if_false,if_true] at fork
    obtain ⟨path,pos⟩ := fork
    rw [if_pos z,if_pos z]
    obtain ⟨more,last⟩ := pos.addi e ptr.skip (.inr (valid 10 (by decide))) 10 (valid 10 (by decide)) 32 site40
    refine ⟨_,p1.trans (p2.trans (path.trans more)),⟨sp.skip.keep (by decide),owner.skip.keep (by decide),
      ?_,h.slots⟩,mem,last,?_⟩
    · unfold set skipped stage
      repeat apply Native.initialized_put
      exact h.init
    · have word := written last (by decide)
      have addr : conn s + sign_extend (m:=64) (1832 : BitVec 12) +
          sign_extend (m:=64) (32 : BitVec 12) = conn s+1864 := by rw [BitVec.add_assoc];rfl
      have castWord {u : RAMMachine} {x y : Address} (v : HasWord u 10 x) (eq : x = y) :
          HasWord u 10 y := by rw [← eq];exact v
      exact castWord word addr
  · have test : Condition.holds .ne r 0 = true := by simp [Condition.holds];exact z
    simp only [test,Bool.false_eq_true,if_false,if_true] at fork
    obtain ⟨path,pos⟩ := fork
    rw [if_neg z,if_neg z]
    refine ⟨_,p1.trans (p2.trans path),⟨sp.jump,owner.jump,?_,h.slots⟩,mem,pos,ptr.jump⟩
    unfold jumped set stage
    repeat apply Native.initialized_put
    exact h.init

end Quic.NextRxKeys.RISCV64
