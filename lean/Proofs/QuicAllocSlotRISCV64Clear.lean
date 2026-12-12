import Proofs.QuicAllocSlotRISCV64Header

noncomputable section
namespace Quic.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

def zeroWords (a : Invocation) (slot : Address) : Nat → RAMMachine → RAMMachine
  | 0, s => s
  | n + 1, s => zeroWords a slot n (patch s (a.physical (slot + BitVec.ofNat 64 (8 * (n + 1)))) 8 0)

theorem zeroWords_congr {a : Invocation} {s t : RAMMachine} (h : s.mem = t.mem) (slot : Address) (n : Nat) :
    (zeroWords a slot n s).mem = (zeroWords a slot n t).mem := by
  induction n generalizing s t with
  | zero => exact h
  | succ n ih => exact ih (patch_mem_congr h _ 8 _)

def BodyEnd (n : Nat) : Nat := if n = 0 then 76 else 56

theorem decWord (n : Nat) :
    BitVec.ofNat 64 (8 * (n + 1)) + sign_extend (m := 64) (-8 : BitVec 12) = BitVec.ofNat 64 (8 * n) := by
  rw [show 8 * (n + 1) = 8 * n + 8 by omega, BitVec.ofNat_add]
  change _ + 8#64 + 18446744073709551608#64 = _
  simp [BitVec.add_assoc]

set_option maxHeartbeats 2000000 in
theorem clear_one {a : Invocation} {load : Load .linuxRV} {s : RAMMachine} {i : Nat}
    (e : LoadedEntry load a) (h : At (a := a) load s 56) (n : Nat)
    (hi : i < (key load.actualEntry a).count) (remaining : n + 1 < (key load.actualEntry a).stride / 8)
    (regs : let p := key load.actualEntry a; BodyRegs p s (slotAt p i))
    (width : HasWord s 12 (BitVec.ofNat 64 (8 * (n + 2)))) :
    let p := key load.actualEntry a
    let slot := slotAt p i
    ∃ t, Steps p.entry (zeroTrace p slot n) s t ∧ At (a := a) load t (BodyEnd n) ∧
      BodyRegs p t slot ∧ HasWord t 12 (BitVec.ofNat 64 (8 * (n + 1))) ∧
      t.mem = (patch s (a.physical (slot + BitVec.ofNat 64 (8 * (n + 1)))) 8 0).mem := by
  let p := key load.actualEntry a
  let b := load.actualEntry
  let slot := slotAt p i
  let delta := BitVec.ofNat 64 (8 * (n + 1))
  let ptr := slot + delta
  let d := regStep b 56 s 12 delta
  let k := regStep b 60 d 6 ptr
  let u := storeStep b 64 k (a.physical ptr) 8 0
  let v := regStep b 68 u 6 (BitVec.ofNat 64 (8 * n))
  have r0 : Steps b [event p 56] s d ∧ At (a := a) load d 60 := by
    have step := one_addi e h (by decide) (src := 12) (dst := 12) (by decide) (by decide)
      _ width (-8) rfl
    rw [decWord (n + 1)] at step
    exact step
  have dRegs : BodyRegs p d slot := regs.reg_step (by decide) (by decide) (by decide)
  have dWord : HasWord d 12 delta := word_set (by decide) _
  have r1 : Steps b [event p 60] d k ∧ At (a := a) load k 64 :=
    one_add e r0.2 (by decide) (lhs := 5) (rhs := 12) (dst := 6) (by decide) (by decide) (by decide)
      _ _ dRegs.slot dWord rfl
  have kRegs : BodyRegs p k slot := dRegs.reg_step (by decide) (by decide) (by decide)
  have ptrEq : ptr = p.table + BitVec.ofNat 64 (i * p.stride + 8 * (n + 1)) := slotAddress_add p i _
  have scope : siteWrite p ptr 8 := Or.inr ⟨i, hi, n + 1, remaining, by
    rw [if_neg (by omega : n + 1 ≠ 0)]
    exact ⟨rfl, ptrEq⟩⟩
  have align : ptr.toNat % 8 = 0 := by
    rw [ptrEq]
    exact table_aligned e.leases i _ (by omega)
  have r2 := one_store8 e r1.2 (by decide) (base := 6) (src := 0) (by decide) (by decide)
    ptr 0 ptr (word_set (by decide) _) rfl 0 rfl
    (show ptr + 0#64 = ptr by simp) scope align
  have seen : observe (address b 64) 64 k = event p 64 (some (.write, ptr, 8)) := by
    have rk : k.regs.get? .x6 = some ptr := word_seen (word_set (by decide) _) (by decide)
    simp only [observe, event, address, reg, rk, Option.getD_some]
    rfl
  rw [seen] at r2
  have uWord : HasWord u 12 delta := store_keeps (regStep_keeps dWord (by decide) (by decide) (by decide))
    (by decide) (by decide)
  have r3 : Steps b [event p 68] u v ∧ At (a := a) load v 72 := by
    have step := one_addi e r2.2 (by decide) (src := 12) (dst := 6) (by decide) (by decide)
      _ uWord (-8) rfl
    rw [decWord n] at step
    exact step
  have back : address b 72 + sign_extend (m := 64) (-16 : BitVec 13) = address b 56 := by
    change b + 72#64 + 18446744073709551600#64 = b + 56#64
    bv_omega
  have r4 := one_branch e (dest := 56) r3.2 (by decide) (src := 6) (by decide) _
    (word_set (by decide) _) (-16) false rfl back (by decide)
  have nextRegs : BodyRegs p v slot := kRegs.store_step.reg_step (by decide) (by decide) (by decide)
  have nextWidth : HasWord v 12 delta := regStep_keeps uWord (by decide) (by decide) (by decide)
  have lead := steps_append r0.1 (steps_append r1.1 (steps_append r2.1 r3.1))
  by_cases done : n = 0
  · have finish := (by simpa [done] using r4 :
      Steps b [event p 72] v (skipStep b 72 v) ∧ At (a := a) load (skipStep b 72 v) 76)
    exact ⟨_, steps_append lead finish.1, by simpa [BodyEnd, done] using finish.2,
      nextRegs.skip_step, skip_keeps nextWidth (by decide) (by decide), rfl⟩
  · have nz : BitVec.ofNat 64 (8 * n) ≠ 0#64 := by
      intro eq
      have stride := supportedStride_words e.leases.stride
      have val := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at val
      change 8 * n = 0 at val
      omega
    have more := (by simpa [nz] using r4 :
      Steps b [event p 72] v (jumpStep b 72 v (address b 56)) ∧
        At (a := a) load (jumpStep b 72 v (address b 56)) 56)
    exact ⟨_, steps_append lead more.1, by simpa [BodyEnd, done] using more.2,
      nextRegs.jump_step, jump_keeps nextWidth (by decide) (by decide), rfl⟩

theorem clear_body {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a)
    {i : Nat} (hi : i < (key load.actualEntry a).count) (n : Nat)
    (width : n < (key load.actualEntry a).stride/8) {s : RAMMachine}
    (h : At (a := a) load s (BodyEnd n))
    (regs : let p := key load.actualEntry a; BodyRegs p s (slotAt p i))
    (remaining : HasWord s 12 (BitVec.ofNat 64 (8 * (n + 1)))) :
    let p := key load.actualEntry a
    let slot := slotAt p i
    ∃ t, Steps p.entry ((List.range n).reverse.flatMap (zeroTrace p slot)) s t ∧
      At (a := a) load t 76 ∧ BodyRegs p t slot ∧ t.mem = (zeroWords a slot n s).mem := by
  let p := key load.actualEntry a
  induction n generalizing s with
  | zero => exact ⟨s, .nil _, h, regs, rfl⟩
  | succ n ih =>
    obtain ⟨u, block, atU, keep, wide, mem⟩ := clear_one e h n hi width regs remaining
    obtain ⟨t, tail, atT, regsT, memT⟩ := ih (by omega) atU keep wide
    refine ⟨t, ?_, atT, regsT, ?_⟩
    · rw [List.range_succ, List.reverse_append, List.flatMap_append]
      exact steps_append block tail
    · exact memT.trans (zeroWords_congr mem _ _)

end Quic.AllocSlot.RISCV64
