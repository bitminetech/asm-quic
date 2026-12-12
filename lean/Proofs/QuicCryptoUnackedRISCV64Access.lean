import Proofs.QuicCryptoUnackedRISCV64ALU

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000


theorem mappedRead {s : Guest} {m : RAMMachine} (memory : m.mem = s.machine.mem) (a : Baseline.Address) :
    mappedBytes (liveMapping s m) a 8 = readWord (byte s) a := by
  rw [mappedWord]
  congr 1
  funext p
  change (m.mem[_]?).getD 0 = (s.machine.mem[_]?).getD 0
  rw [memory]

theorem mappedByte {s : Guest} {m : RAMMachine} (memory : m.mem = s.machine.mem) (a : Baseline.Address) :
    mappedBytes (liveMapping s m) a 1 = byte s a := by
  simp [mappedBytes, liveMapping, liveByte, byte, memory]

structure Transferred (s : Guest) (base : Baseline.Address) (m t : RAMMachine) (i : Nat) : Prop where
  frame : Framed s t
  pc : At base t i
  mem : t.mem = m.mem
  kept : ∀ k, k ≠ .nextPC → k ≠ .PC → t.regs.get? k = m.regs.get? k

theorem Transferred.keep {s : Guest} {base : Baseline.Address} {m t : RAMMachine} {i : Nat}
    {k : Register} {w : RegisterType k}
    (u : Transferred s base m t i) (h : Holds m k w)
    (hn : k ≠ .nextPC) (hp : k ≠ .PC) : Holds t k w :=
  (u.kept k hn hp).trans h

theorem transfer {s : Guest} {base : Baseline.Address} {m : RAMMachine} (fr : Framed s m) (i : Nat) :
    Transferred s base m (jump base m i) i := by
  refine ⟨jumpFrame fr i, read_put _ _ _, rfl, ?_⟩
  intro k hn hp
  exact (read_put_other _ _ _ _ hp).trans (read_put_other _ _ _ _ hn)

theorem load0 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 0)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x11 pointer) (locEq : pointer + 0 = loc)
    (valid : fits s.layout.stateRegion loc 8 ∨ fits s.layout.requestRegion loc 8) (align : loc.toNat % 8 = 0) :
    ∃ t, Executes [readAt l.actualEntry 0 2 loc] m t ∧
      Updated s l.actualEntry m t 2 .x13 (readWord (byte s) loc) := by
  refine ⟨_, loadWordStep e fr 0 2 (by decide) (by decide) pc (r 11) (r 13)
    0 .x13 (by decide) loc pointer locEq valid align rfl (read11 ptr)
    (read11 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x13 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedRead memory]
  rfl

theorem load2 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 2)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x11 pointer) (locEq : pointer + 8 = loc)
    (valid : fits s.layout.stateRegion loc 8 ∨ fits s.layout.requestRegion loc 8) (align : loc.toNat % 8 = 0) :
    ∃ t, Executes [readAt l.actualEntry 2 2 loc] m t ∧
      Updated s l.actualEntry m t 4 .x14 (readWord (byte s) loc) := by
  refine ⟨_, loadWordStep e fr 2 2 (by decide) (by decide) pc (r 11) (r 14)
    8 .x14 (by decide) loc pointer locEq valid align rfl (read11 ptr)
    (read11 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x14 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedRead memory]
  rfl

theorem load16 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 16)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x15 pointer) (locEq : pointer + 728 = loc)
    (valid : fits s.layout.stateRegion loc 8 ∨ fits s.layout.requestRegion loc 8) (align : loc.toNat % 8 = 0) :
    ∃ t, Executes [readAt l.actualEntry 16 4 loc] m t ∧
      Updated s l.actualEntry m t 20 .x15 (readWord (byte s) loc) := by
  refine ⟨_, loadWordStep e fr 16 4 (by decide) (by decide) pc (r 15) (r 15)
    728 .x15 (by decide) loc pointer locEq valid align rfl (read15 ptr)
    (read15 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x15 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedRead memory]
  rfl

theorem load28 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 28)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x13 pointer) (locEq : pointer + 24 = loc)
    (valid : fits s.layout.stateRegion loc 8 ∨ fits s.layout.requestRegion loc 8) (align : loc.toNat % 8 = 0) :
    ∃ t, Executes [readAt l.actualEntry 28 4 loc] m t ∧
      Updated s l.actualEntry m t 32 .x16 (readWord (byte s) loc) := by
  refine ⟨_, loadWordStep e fr 28 4 (by decide) (by decide) pc (r 13) (r 16)
    24 .x16 (by decide) loc pointer locEq valid align rfl (read13 ptr)
    (read13 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x16 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedRead memory]
  rfl

theorem load36 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 36)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x13 pointer) (locEq : pointer + 0 = loc)
    (valid : fits s.layout.stateRegion loc 8 ∨ fits s.layout.requestRegion loc 8) (align : loc.toNat % 8 = 0) :
    ∃ t, Executes [readAt l.actualEntry 36 4 loc] m t ∧
      Updated s l.actualEntry m t 40 .x17 (readWord (byte s) loc) := by
  refine ⟨_, loadWordStep e fr 36 4 (by decide) (by decide) pc (r 13) (r 17)
    0 .x17 (by decide) loc pointer locEq valid align rfl (read13 ptr)
    (read13 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x17 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedRead memory]
  rfl

theorem load42 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 42)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x13 pointer) (locEq : pointer + 8 = loc)
    (valid : fits s.layout.stateRegion loc 8 ∨ fits s.layout.requestRegion loc 8) (align : loc.toNat % 8 = 0) :
    ∃ t, Executes [readAt l.actualEntry 42 4 loc] m t ∧
      Updated s l.actualEntry m t 46 .x5 (readWord (byte s) loc) := by
  refine ⟨_, loadWordStep e fr 42 4 (by decide) (by decide) pc (r 13) (r 5)
    8 .x5 (by decide) loc pointer locEq valid align rfl (read13 ptr)
    (read13 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x5 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedRead memory]
  rfl

theorem load50 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 50)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x13 pointer) (locEq : pointer + 16 = loc)
    (valid : fits s.layout.stateRegion loc 8 ∨ fits s.layout.requestRegion loc 8) (align : loc.toNat % 8 = 0) :
    ∃ t, Executes [readAt l.actualEntry 50 4 loc] m t ∧
      Updated s l.actualEntry m t 54 .x6 (readWord (byte s) loc) := by
  refine ⟨_, loadWordStep e fr 50 4 (by decide) (by decide) pc (r 13) (r 6)
    16 .x6 (by decide) loc pointer locEq valid align rfl (read13 ptr)
    (read13 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x6 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedRead memory]
  rfl

theorem load58 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 58)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x6 pointer) (locEq : pointer + 19 = loc)
    (valid : fits s.layout.stateRegion loc 1 ∨ fits s.layout.requestRegion loc 1) :
    ∃ t, Executes [readByteAt l.actualEntry 58 4 loc] m t ∧
      Updated s l.actualEntry m t 62 .x7 ((byte s loc).setWidth 64) := by
  refine ⟨_, loadByteStep e fr 58 4 (by decide) (by decide) pc (r 6) (r 7)
    19 .x7 (by decide) loc pointer locEq valid rfl (read6 ptr)
    (read6 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x7 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedByte memory]
  rfl

theorem load70 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 70)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x6 pointer) (locEq : pointer + 18 = loc)
    (valid : fits s.layout.stateRegion loc 1 ∨ fits s.layout.requestRegion loc 1) :
    ∃ t, Executes [readByteAt l.actualEntry 70 4 loc] m t ∧
      Updated s l.actualEntry m t 74 .x7 ((byte s loc).setWidth 64) := by
  refine ⟨_, loadByteStep e fr 70 4 (by decide) (by decide) pc (r 6) (r 7)
    18 .x7 (by decide) loc pointer locEq valid rfl (read6 ptr)
    (read6 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x7 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedByte memory]
  rfl

theorem load78 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 78)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x6 pointer) (locEq : pointer + 20 = loc)
    (valid : fits s.layout.stateRegion loc 1 ∨ fits s.layout.requestRegion loc 1) :
    ∃ t, Executes [readByteAt l.actualEntry 78 4 loc] m t ∧
      Updated s l.actualEntry m t 82 .x7 ((byte s loc).setWidth 64) := by
  refine ⟨_, loadByteStep e fr 78 4 (by decide) (by decide) pc (r 6) (r 7)
    20 .x7 (by decide) loc pointer locEq valid rfl (read6 ptr)
    (read6 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x7 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedByte memory]
  rfl

theorem load90 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 90)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x13 pointer) (locEq : pointer + 0 = loc)
    (valid : fits s.layout.stateRegion loc 1 ∨ fits s.layout.requestRegion loc 1) :
    ∃ t, Executes [readByteAt l.actualEntry 90 4 loc] m t ∧
      Updated s l.actualEntry m t 94 .x11 ((byte s loc).setWidth 64) := by
  refine ⟨_, loadByteStep e fr 90 4 (by decide) (by decide) pc (r 13) (r 11)
    0 .x11 (by decide) loc pointer locEq valid rfl (read13 ptr)
    (read13 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x11 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedByte memory]
  rfl

theorem load100 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 100)
    (memory : m.mem = s.machine.mem) {pointer loc : Baseline.Address}
    (ptr : Holds m .x13 pointer) (locEq : pointer + 8 = loc)
    (valid : fits s.layout.stateRegion loc 8 ∨ fits s.layout.requestRegion loc 8) (align : loc.toNat % 8 = 0) :
    ∃ t, Executes [readAt l.actualEntry 100 2 loc] m t ∧
      Updated s l.actualEntry m t 102 .x11 (readWord (byte s) loc) := by
  refine ⟨_, loadWordStep e fr 100 2 (by decide) (by decide) pc (r 13) (r 11)
    8 .x11 (by decide) loc pointer locEq valid align rfl (read13 ptr)
    (read13 (read_staged ptr (by decide))) _ ?_, afterUpdate fr .x11 _ (by decide)
    (by simp [ScratchRegister])⟩
  rw [mappedRead memory]
  rfl

theorem branch32 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 32)
    {a : Baseline.Address} (ha : Holds m .x16 a) (next : Nat)
    (dest : (if branchCond a 0 .BEQ then 142 else 36) = next) :
    ∃ t, Executes [plain l.actualEntry 32 4] m t ∧ Transferred s l.actualEntry m t next := by
  subst next
  exact ⟨_, branchStep e fr 32 142 4 (by decide) (by decide) (by decide) pc (110)
    (branchTarget _ 32 142 (110) (by decide)) .BEQ (Or.inr (.inr (.inl rfl))) (r 16) (r 0) a 0 rfl
    (read16 (read_staged ha (by decide))) (read0 _), transfer fr _⟩

theorem branch66 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 66)
    {a : Baseline.Address} (ha : Holds m .x7 a) (next : Nat)
    (dest : (if branchCond a 0 .BEQ then 126 else 70) = next) :
    ∃ t, Executes [plain l.actualEntry 66 4] m t ∧ Transferred s l.actualEntry m t next := by
  subst next
  exact ⟨_, branchStep e fr 66 126 4 (by decide) (by decide) (by decide) pc (60)
    (branchTarget _ 66 126 (60) (by decide)) .BEQ (Or.inr (.inr (.inl rfl))) (r 7) (r 0) a 0 rfl
    (read7 (read_staged ha (by decide))) (read0 _), transfer fr _⟩

theorem branch74 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 74)
    {a : Baseline.Address} (ha : Holds m .x7 a) {b : Baseline.Address} (hb : Holds m .x14 b) (next : Nat)
    (dest : (if branchCond a b .BNE then 126 else 78) = next) :
    ∃ t, Executes [plain l.actualEntry 74 4] m t ∧ Transferred s l.actualEntry m t next := by
  subst next
  exact ⟨_, branchStep e fr 74 126 4 (by decide) (by decide) (by decide) pc (52)
    (branchTarget _ 74 126 (52) (by decide)) .BNE (Or.inr (.inr (.inr rfl))) (r 7) (r 14) a b rfl
    (read7 (read_staged ha (by decide))) (read14 (read_staged hb (by decide))), transfer fr _⟩

theorem branch86 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 86)
    {a : Baseline.Address} (ha : Holds m .x7 a) (next : Nat)
    (dest : (if branchCond a 0 .BEQ then 126 else 90) = next) :
    ∃ t, Executes [plain l.actualEntry 86 4] m t ∧ Transferred s l.actualEntry m t next := by
  subst next
  exact ⟨_, branchStep e fr 86 126 4 (by decide) (by decide) (by decide) pc (40)
    (branchTarget _ 86 126 (40) (by decide)) .BEQ (Or.inr (.inr (.inl rfl))) (r 7) (r 0) a 0 rfl
    (read7 (read_staged ha (by decide))) (read0 _), transfer fr _⟩

theorem branch96 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 96)
    {a : Baseline.Address} (ha : Holds m .x11 a) {b : Baseline.Address} (hb : Holds m .x10 b) (next : Nat)
    (dest : (if branchCond a b .BNE then 120 else 100) = next) :
    ∃ t, Executes [plain l.actualEntry 96 4] m t ∧ Transferred s l.actualEntry m t next := by
  subst next
  exact ⟨_, branchStep e fr 96 120 4 (by decide) (by decide) (by decide) pc (24)
    (branchTarget _ 96 120 (24) (by decide)) .BNE (Or.inr (.inr (.inr rfl))) (r 11) (r 10) a b rfl
    (read11 (read_staged ha (by decide))) (read10 (read_staged hb (by decide))), transfer fr _⟩

theorem branch130 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 130)
    {a : Baseline.Address} (ha : Holds m .x6 a) {b : Baseline.Address} (hb : Holds m .x5 b) (next : Nat)
    (dest : (if branchCond a b .BNE then 136 else 134) = next) :
    ∃ t, Executes [plain l.actualEntry 130 4] m t ∧ Transferred s l.actualEntry m t next := by
  subst next
  exact ⟨_, branchStep e fr 130 136 4 (by decide) (by decide) (by decide) pc (6)
    (branchTarget _ 130 136 (6) (by decide)) .BNE (Or.inr (.inr (.inr rfl))) (r 6) (r 5) a b rfl
    (read6 (read_staged ha (by decide))) (read5 (read_staged hb (by decide))), transfer fr _⟩

theorem branch138 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 138)
    {a : Baseline.Address} (ha : Holds m .x16 a) (next : Nat)
    (dest : (if branchCond a 0 .BNE then 58 else 142) = next) :
    ∃ t, Executes [plain l.actualEntry 138 4] m t ∧ Transferred s l.actualEntry m t next := by
  subst next
  exact ⟨_, branchStep e fr 138 58 4 (by decide) (by decide) (by decide) pc (-80)
    (branchTarget _ 138 58 (-80) (by decide)) .BNE (Or.inr (.inr (.inr rfl))) (r 16) (r 0) a 0 rfl
    (read16 (read_staged ha (by decide))) (read0 _), transfer fr _⟩

theorem back124 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 124) :
    ∃ t, Executes [plain l.actualEntry 124 2] m t ∧ Transferred s l.actualEntry m t 86 := by
  have delta : address l.actualEntry 124 + sign_extend (m := 64) (-38 : BitVec 21) =
      address l.actualEntry 86 := by
    unfold address
    rw [BitVec.add_assoc]
    rfl
  exact ⟨_, jumpStep e fr 124 86 2 (by decide) (by decide) (by decide) pc _ delta rfl, transfer fr _⟩

end Quic.CryptoUnacked.RISCV64
