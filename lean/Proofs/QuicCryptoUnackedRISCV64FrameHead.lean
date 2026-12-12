import Proofs.QuicCryptoUnackedRISCV64Advance

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000


theorem RingRegs.update {s : Guest} {l : Load .linuxRV} {m t : RAMMachine} {i k j n : Nat}
    {best : UInt64} {rg : Register} {v : RegisterType rg} {new : UInt64}
    (h : RingRegs s l m i j n best) (u : Updated s l.actualEntry m t k rg v)
    (np : Register.x12 ≠ rg ∧ Register.x14 ≠ rg ∧ Register.x17 ≠ rg ∧ Register.x5 ≠ rg ∧
      Register.x6 ≠ rg ∧ Register.x16 ≠ rg) (newBest : Holds t .x15 new.toBitVec) :
    RingRegs s l t k j n new :=
  ⟨u.frame, u.pc, u.mem.trans h.mem,
    h.fixed.update u np.1 np.2.1 np.2.2.1 np.2.2.2.1,
    u.keep h.slot (by decide) (by decide) np.2.2.2.2.1,
    u.keep h.count (by decide) (by decide) np.2.2.2.2.2, newBest⟩

theorem RingRegs.updateSame {s : Guest} {l : Load .linuxRV} {m t : RAMMachine} {i k j n : Nat}
    {best : UInt64} {rg : Register} {v : RegisterType rg}
    (h : RingRegs s l m i j n best) (u : Updated s l.actualEntry m t k rg v)
    (np : Register.x12 ≠ rg ∧ Register.x14 ≠ rg ∧ Register.x17 ≠ rg ∧ Register.x5 ≠ rg ∧
      Register.x6 ≠ rg ∧ Register.x16 ≠ rg ∧ Register.x15 ≠ rg) :
    RingRegs s l t k j n best :=
  h.update u ⟨np.1, np.2.1, np.2.2.1, np.2.2.2.1, np.2.2.2.2.1, np.2.2.2.2.2.1⟩
    (u.keep h.best (by decide) (by decide) np.2.2.2.2.2.2)

theorem RingRegs.transfer {s : Guest} {l : Load .linuxRV} {m t : RAMMachine} {i k j n : Nat}
    {best : UInt64} (h : RingRegs s l m i j n best) (u : Transferred s l.actualEntry m t k) :
    RingRegs s l t k j n best :=
  ⟨u.frame, u.pc, u.mem.trans h.mem, h.fixed.transfer u, u.keep h.slot (by decide) (by decide),
    u.keep h.count (by decide) (by decide), u.keep h.best (by decide) (by decide)⟩

def framePtr (b : Layout) (j i : Nat) : Baseline.Address := address (b.slot j) (frameOffset i)
def packedPtr (b : Layout) (j i : Nat) : Baseline.Address := address (b.slot j) (packedOffset i)
def frameCheck (base : Baseline.Address) : List Access := [plain base 86 4]
def kindTrace (base : Baseline.Address) (b : Layout) (j i : Nat) : List Access :=
  [readByteAt base 90 4 (framePtr b j i), plain base 94 2, plain base 96 4]

structure FrameRegs (s : Guest) (l : Load .linuxRV) (m : RAMMachine) (pc j n i remaining : Nat)
    (best : UInt64) : Prop where
  ring : RingRegs s l m pc j n best
  ptr : Holds m .x13 (framePtr s.layout j i)
  frames : Holds m .x7 (BitVec.ofNat 64 remaining)

theorem frameCheckStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    {j n i remaining : Nat} {best : UInt64}
    (amount : remaining ≤ 6) (h : FrameRegs s l m 86 j n i remaining best) :
    ∃ t, Executes (frameCheck l.actualEntry) m t ∧
      FrameRegs s l t (if remaining = 0 then 126 else 90) j n i remaining best := by
  have branch : (if branchCond (BitVec.ofNat 64 remaining) 0 .BEQ then 126 else 90) =
      (if remaining = 0 then 126 else 90) := by
    have eq0 : BitVec.ofNat 64 remaining = 0 ↔ remaining = 0 := by
      rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remaining < 2^64)]
      rfl
    simp only [branchCond, beq_iff_eq, eq0]
  obtain ⟨t, w, u⟩ := branch86 e h.ring.frame h.ring.pc h.frames _ branch
  exact ⟨t, w, h.ring.transfer u, u.keep h.ptr (by decide) (by decide),
    u.keep h.frames (by decide) (by decide)⟩

theorem kindStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    {j n i remaining : Nat} {best : UInt64}
    (row : j < s.layout.count) (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space)
    (ix : i < (s.layout.record s.slots j).frames.length)
    (h : FrameRegs s l m 90 j n i remaining best) :
    ∃ t, Executes (kindTrace l.actualEntry s.layout j i) m t ∧
      FrameRegs s l t (if ((s.layout.record s.slots j).frames[i]).kind = 1 then 100 else 120)
        j n i remaining best := by
  let f := (s.layout.record s.slots j).frames[i]
  have lim := e.wellFormed.frameLimit j row live space
  have region : fits s.layout.stateRegion (framePtr s.layout j i) 1 :=
    fit_slot e.wellFormed row (off := frameOffset i) (width := 1) (by decide) (by
      unfold frameOffset recordSize
      change (s.layout.record s.slots j).frames.length ≤ 6 at lim
      omega)
  obtain ⟨a, wa, ua⟩ := load90 e h.ring.frame h.ring.pc h.ring.mem h.ptr (BitVec.add_zero _) (.inl region)
  have kind : Holds a .x11 (f.kind.toBitVec.setWidth 64) := by
    simpa only [framePtr, e.layout.kind j row live space i ix] using ua.value
  have ra := h.ring.updateSame ua (by decide)
  obtain ⟨b, wb, ub⟩ := alu94 e ra.frame ra.pc
  have rb := ra.updateSame ub (by decide)
  have kindB := ub.keep kind (by decide) (by decide) (by decide)
  have matchWord : f.kind.toBitVec.setWidth 64 = 1 ↔ f.kind = 1 := by
    rw [BitVec.toNat_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := f.kind.toBitVec.isLt; omega)]
    change f.kind.toNat = (1 : UInt8).toNat ↔ f.kind = 1
    rw [UInt8.toNat_inj]
  have branch : (if branchCond (f.kind.toBitVec.setWidth 64) 1 .BNE then 120 else 100) =
      (if f.kind = 1 then 100 else 120) := by
    by_cases yes : f.kind = 1
    · simp [branchCond, yes, matchWord.mpr yes]
    · have no := fun eq => yes (matchWord.mp eq)
      simpa [branchCond, yes] using no
  obtain ⟨t, wt, ut⟩ := branch96 e rb.frame rb.pc kindB ub.value _ branch
  exact ⟨t, append wa (append wb wt), rb.transfer ut,
    ut.keep (ub.keep (ua.keep h.ptr (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
      (by decide) (by decide),
    ut.keep (ub.keep (ua.keep h.frames (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
      (by decide) (by decide)⟩

end Quic.CryptoUnacked.RISCV64
