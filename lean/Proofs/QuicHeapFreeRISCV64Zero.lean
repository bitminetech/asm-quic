import Proofs.QuicHeapFreeRISCV64Ops

noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

def returnTrace (p : Buffers) : List Event := [plain p 190, plain p 192]
def offsetTrace (p : Buffers) : List Event := [readEvent p 0 p.offset 8, plain p 2]
def zeroTrace (p : Buffers) : List Event := offsetTrace p ++ returnTrace p

theorem zero_return {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : LoadedEntry load a) (atSite : At (a := a) load s 190) :
    let p := buffers load.actualEntry a
    ∃ t, Tracked p.entry (returnTrace p) s t ∧ t.regs.get? .PC = some (returnPC load) ∧
      t.regs.get? .x1 = some (returnPC load) ∧ ResidentFrame a.footprint a.initial t ∧
      reg t .x10 = 0 ∧ t.mem = s.mem := by
  let p := buffers load.actualEntry a
  have a1 := one_addi entry (src := 0) (dst := 10) atSite (by decide)
    (by decide) (by decide) 0 (by rfl) 0 rfl
  have b1 := one_return entry (off := 192) a1.2 (by decide) rfl
  have result := tracked_append a1.1 b1.1
  have x : HasWord (jumpStep p.entry 192 (regStep p.entry 190 s 10 0) (returnPC load)) 10 0 :=
    jump_keeps (word_set (base := p.entry) (off := 190) (s := s) (n := 10) (by decide) 0)
      (by decide) (by decide)
  refine ⟨_, result, b1.2.1, ?_, b1.2.2, ?_, rfl⟩
  · exact (b1.2.2.1 .x1 (by simp [ScratchRegister])).symm.trans entry.link
  · exact reg_value x (by decide)

private theorem offset_test (n : Nat) (nFit : n < 2^64) :
    Condition.holds .eq (BitVec.ofNat 64 n) 0 = decide (n = 0) := by
  change decide (BitVec.ofNat 64 n = 0) = decide (n = 0)
  by_cases z : n = 0
  · subst n
    rfl
  · have neq : BitVec.ofNat 64 n ≠ 0 := by
      intro eq
      apply z
      have x := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFit] at x
      exact x
    exact (decide_eq_false neq).trans (decide_eq_false z).symm

theorem entry_offset {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    let n := offsetWord (bytes a a.initial) p
    ∃ t, Tracked p.entry (offsetTrace p) a.initial t ∧ At (a := a) load t (if n = 0 then 190 else 4) ∧
      HasWord t 10 p.state ∧ HasWord t 11 (BitVec.ofNat 64 n) ∧ t.mem = a.initial.mem := by
  dsimp only
  let p := buffers load.actualEntry a
  let s := a.initial
  let n := offsetWord (bytes a s) p
  let u := regStep p.entry 0 s 11 (BitVec.ofNat 64 n)
  have l : Leases p imageBytes.length 0 := entry.leases
  have valid := l.valid p.offsetRegion (by simp)
  have canRead : siteRead p p.offset 8 :=
    ⟨Or.inr rfl, l.aligned p.offset (by simp), Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  have atOffset : HasWord s 11 p.offset := entry.offsetReg
  have state : HasWord s 10 p.state := entry.stateReg
  have value : mappedBytes (mapping a s) p.offset 8 = BitVec.ofNat 64 n :=
    word_nat (mapped_readLE _ _ _ _ valid)
  have a1 := one_load8 entry (s := s) (off := 0) (src := 11) (dst := 11) (entry_at entry) (by decide)
    (by decide) (by decide) p.offset atOffset 0 rfl (by
      change siteRead p (p.offset + 0#64) 8
      rw [BitVec.add_zero]
      exact canRead)
  have output : mappedBytes (mapping a s) (p.offset + sign_extend (m := 64) (0#12)) 8 =
      BitVec.ofNat 64 n := by
    change mappedBytes (mapping a s) (p.offset+0#64) 8 = _
    rw [BitVec.add_zero]
    exact value
  let result (v : Address) := Tracked p.entry [observe (address p.entry 0) 0 s] s
      (regStep p.entry 0 s 11 v) ∧ At (a := a) load (regStep p.entry 0 s 11 v) 2
  have beforeRewrite : result (mappedBytes (mapping a s) (p.offset + sign_extend (m := 64) (0#12)) 8) := a1
  have afterRewrite : result (BitVec.ofNat 64 n) := output ▸ beforeRewrite
  have b1 : At (a := a) load u 2 := afterRewrite.2
  have a2 := one_branch entry (off := 2) (target := 190) (lhs := 11) (rhs := 0)
    b1 (by decide) .eq 188 (BitVec.ofNat 64 n) 0
    (by decide) (by decide) (word_set (base := p.entry) (off := 0) (s := s) (by decide) _) (by rfl) (by rfl)
    (pc_relative _ (off := 2) (dest := 190) _ (by decide)) (by decide)
  have valueNat : (mappedBytes (mapping a s) p.offset 8).toNat = n := mapped_readLE a s p.offset 8 valid
  have nFit : n < 2^64 := by rw [← valueNat]; exact (mappedBytes (mapping a s) p.offset 8).isLt
  have cond := offset_test n nFit
  have s10 : HasWord u 10 p.state := regStep_keeps state (by decide) (by decide) (by decide)
  have u11 : HasWord u 11 (BitVec.ofNat 64 n) := word_set (by decide) _
  have first : Tracked p.entry [readEvent p 0 p.offset 8] s u := by
    have observed : observe (address p.entry 0) 0 s = readEvent p 0 p.offset 8 := rfl
    exact observed ▸ afterRewrite.1
  change ∃ t, Tracked p.entry (offsetTrace p) s t ∧ At (a := a) load t (if n = 0 then 190 else 4) ∧
    HasWord t 10 p.state ∧ HasWord t 11 (BitVec.ofNat 64 n) ∧ t.mem = s.mem
  by_cases nz : n = 0
  · have test : Condition.holds .eq (BitVec.ofNat 64 n) 0 = true := cond.trans (decide_eq_true nz)
    simp only [test, if_true] at a2
    rw [if_pos nz]
    exact ⟨_, tracked_append first a2.1, a2.2, jump_keeps s10 (by decide) (by decide),
      jump_keeps u11 (by decide) (by decide), rfl⟩
  · have test : Condition.holds .eq (BitVec.ofNat 64 n) 0 = false := cond.trans (decide_eq_false nz)
    simp only [test, Bool.false_eq_true, if_false] at a2
    rw [if_neg nz]
    exact ⟨_, tracked_append first a2.1, a2.2, skip_keeps s10 (by decide) (by decide),
      skip_keeps u11 (by decide) (by decide), rfl⟩

theorem zero_execution {a : Invocation} {load : Load .linuxRV}
    (entry : LoadedEntry load a) (zero : offsetWord (bytes a a.initial) (buffers load.actualEntry a) = 0) :
    ∃ t, registered.run load a (zeroTrace (buffers load.actualEntry a)) (a,t) ∧
      registered.returned load a (a,t) ∧ reg t .x10 = 0 ∧ t.mem = a.initial.mem := by
  obtain ⟨s, ts, atPoint, _, _, same⟩ := entry_offset entry
  have atReturn : At (a := a) load s 190 := by simpa only [zero, if_pos rfl] using atPoint
  obtain ⟨t, tt, pc, link, frame, value, mem⟩ := zero_return entry atReturn
  exact ⟨t, ⟨rfl, (tracked_append ts tt).steps, pc⟩, ⟨pc, link, frame⟩, value, mem.trans same⟩

end Quic.HeapFree.RISCV64
