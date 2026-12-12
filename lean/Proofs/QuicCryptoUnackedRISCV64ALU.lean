import Proofs.QuicCryptoUnackedRISCV64Scalar

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def At (base : Baseline.Address) (m : RAMMachine) (i : Nat) : Prop :=
  m.regs.get? .PC = some (address base i)

def Framed (s : Guest) (m : RAMMachine) : Prop :=
  ProtectedFrame s.footprint s.machine m

def Holds (m : RAMMachine) (rg : Register) (v : RegisterType rg) : Prop :=
  m.regs.get? rg = some v

structure Updated (s : Guest) (base : Baseline.Address) (m t : RAMMachine) (i : Nat)
    (rg : Register) (v : RegisterType rg) : Prop where
  frame : Framed s t
  pc : At base t i
  value : Holds t rg v
  mem : t.mem = m.mem
  kept : ∀ k, k ≠ .nextPC → k ≠ .PC → k ≠ rg → t.regs.get? k = m.regs.get? k

theorem Updated.keep {s : Guest} {base : Baseline.Address} {m t : RAMMachine} {i : Nat}
    {rg k : Register} {v : RegisterType rg} {w : RegisterType k}
    (u : Updated s base m t i rg v) (h : Holds m k w)
    (hn : k ≠ .nextPC) (hp : k ≠ .PC) (hr : k ≠ rg) : Holds t k w :=
  (u.kept k hn hp hr).trans h

theorem afterUpdate {s : Guest} {b : Baseline.Address} {m : RAMMachine} {i n : Nat}
    (fr : Framed s m) (rg : Register) (v : RegisterType rg) (hp : rg ≠ .PC)
    (sc : ScratchRegister rg) :
    Updated s b m (retired (put (staged b m i n) rg v) (address b (i+n))) (i+n) rg v := by
  refine ⟨afterValue fr rg v sc, read_put _ _ _, ?_, rfl, ?_⟩
  · exact (read_put_other _ _ _ _ hp).trans (read_put _ _ _)
  · intro k hn hp hr
    exact (read_put_other _ _ _ _ hp).trans
      ((read_put_other _ _ _ _ hr).trans (read_put_other _ _ _ _ hn))

def plainInstruction : instruction → Bool
  | .LOAD _ | .STORE _ => false
  | _ => true

theorem observePlain {m : RAMMachine} {base : Baseline.Address} {i n : Nat}
    (pc : At base m i) (ins : instruction)
    (h : plainInstruction ins = true) :
    (observed (fetchWidth i n) ins).run m = .ok (plain base i n) m := by
  have atPC : (get_arch_pc ()).run m = .ok (address base i) m := run_read _ _ _ pc
  cases ins <;> simp_all [plainInstruction, observed, run_bind, run_map, run_pure, plain]

theorem aluStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) {i n : Nat}
    (atPC : At l.actualEntry m i)
    (whereCode : i ∈ sites) (ins : instruction)
    (dec : decodedAt i = (n, ins))
    (plainIns : plainInstruction ins = true)
    (rg : Register) (v : RegisterType rg) (hn : Register.nextPC ≠ rg) (hp : rg ≠ .PC)
    (sc : ScratchRegister rg)
    (effect : (scalar ins).run (staged l.actualEntry m i n) =
      .ok (.Retire_Success ()) (put (staged l.actualEntry m i n) rg v)) :
    ∃ t, Executes [plain l.actualEntry i n] m t ∧ Updated s l.actualEntry m t (i+n) rg v :=
  ⟨_, step_value e fr i n whereCode (codeEven _ whereCode) atPC ins dec rg v hn
    (observePlain atPC ins plainIns) effect, afterUpdate fr rg v hp sc⟩

private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

private theorem lowMul (v : Baseline.Address) :
    mult_to_bits_half .Signed .Signed v (496 : Baseline.Address) .Low = v * 496 := by
  change ((BitVec.ofInt 129 (v.toInt * (496 : Baseline.Address).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem alu4 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 4) {a b : Baseline.Address} (ha : Holds m .x13 a) (hb : Holds m .x10 b) :
    ∃ t, Executes [plain l.actualEntry 4 2] m t ∧ Updated s l.actualEntry m t 6 .x13 (a + b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 10, r 13, r 13, .ADD)) rfl rfl .x13 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read13 (read_staged (b := l.actualEntry) (i := 4) (n := 2) ha (by decide))
  have qb := read10 (read_staged (b := l.actualEntry) (i := 4) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  rfl

theorem alu6 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 6) :
    ∃ t, Executes [plain l.actualEntry 6 4] m t ∧ Updated s l.actualEntry m t 10 .x15 (496) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((496), r 0, r 15, .ADDI)) rfl rfl .x15 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  simp only [scalar, execute_ITYPE, run_bind, run_pure, read0]
  rfl

theorem alu10 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 10) {a : Baseline.Address} (ha : Holds m .x14 a) (hb : Holds m .x15 496) :
    ∃ t, Executes [plain l.actualEntry 10 4] m t ∧ Updated s l.actualEntry m t 14 .x15 (a * 496) := by
  apply aluStep e fr pc (by decide) (.MUL (r 15, r 14, r 15, ⟨.Low, .Signed, .Signed⟩)) rfl rfl .x15 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read14 (read_staged (b := l.actualEntry) (i := 10) (n := 4) ha (by decide))
  have qb := read15 (read_staged (b := l.actualEntry) (i := 10) (n := 4) hb (by decide))
  simp only [scalar, execute_MUL, run_bind, run_pure, qa, qb, mul_op.signed_rs1, mul_op.signed_rs2, mul_op.result_part]
  erw [lowMul]
  rfl

theorem alu14 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 14) {a b : Baseline.Address} (ha : Holds m .x15 a) (hb : Holds m .x13 b) :
    ∃ t, Executes [plain l.actualEntry 14 2] m t ∧ Updated s l.actualEntry m t 16 .x15 (a + b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 13, r 15, r 15, .ADD)) rfl rfl .x15 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read15 (read_staged (b := l.actualEntry) (i := 14) (n := 2) ha (by decide))
  have qb := read13 (read_staged (b := l.actualEntry) (i := 14) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  rfl

theorem alu20 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 20) :
    ∃ t, Executes [plain l.actualEntry 20 2] m t ∧ Updated s l.actualEntry m t 22 .x5 (4096) := by
  apply aluStep e fr pc (by decide) (.UTYPE (1, r 5, .LUI)) rfl rfl .x5 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  simp only [scalar, execute_UTYPE, run_bind, run_pure]
  rfl

theorem alu22 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 22) {a : Baseline.Address} (ha : Holds m .x5 a) :
    ∃ t, Executes [plain l.actualEntry 22 4] m t ∧ Updated s l.actualEntry m t 26 .x5 (a + (-1904)) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((-1904), r 5, r 5, .ADDI)) rfl rfl .x5 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read5 (read_staged (b := l.actualEntry) (i := 22) (n := 4) ha (by decide))
  simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
  rfl

theorem alu26 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 26) {a b : Baseline.Address} (ha : Holds m .x13 a) (hb : Holds m .x5 b) :
    ∃ t, Executes [plain l.actualEntry 26 2] m t ∧ Updated s l.actualEntry m t 28 .x13 (a + b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 5, r 13, r 13, .ADD)) rfl rfl .x13 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read13 (read_staged (b := l.actualEntry) (i := 26) (n := 2) ha (by decide))
  have qb := read5 (read_staged (b := l.actualEntry) (i := 26) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  rfl

theorem alu40 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 40) {a b : Baseline.Address} (ha : Holds m .x17 a) (hb : Holds m .x10 b) :
    ∃ t, Executes [plain l.actualEntry 40 2] m t ∧ Updated s l.actualEntry m t 42 .x17 (a + b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 10, r 17, r 17, .ADD)) rfl rfl .x17 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read17 (read_staged (b := l.actualEntry) (i := 40) (n := 2) ha (by decide))
  have qb := read10 (read_staged (b := l.actualEntry) (i := 40) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  rfl

theorem alu46 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 46) {a : Baseline.Address} (ha : Holds m .x5 a) :
    ∃ t, Executes [plain l.actualEntry 46 2] m t ∧ Updated s l.actualEntry m t 48 .x5 (a <<< 7) := by
  apply aluStep e fr pc (by decide) (.SHIFTIOP ((7), r 5, r 5, .SLLI)) rfl rfl .x5 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read5 (read_staged (b := l.actualEntry) (i := 46) (n := 2) ha (by decide))
  simp only [scalar, execute_SHIFTIOP, run_bind, run_pure, qa]
  rfl

theorem alu48 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 48) {a b : Baseline.Address} (ha : Holds m .x5 a) (hb : Holds m .x17 b) :
    ∃ t, Executes [plain l.actualEntry 48 2] m t ∧ Updated s l.actualEntry m t 50 .x5 (a + b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 17, r 5, r 5, .ADD)) rfl rfl .x5 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read5 (read_staged (b := l.actualEntry) (i := 48) (n := 2) ha (by decide))
  have qb := read17 (read_staged (b := l.actualEntry) (i := 48) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  rfl

theorem alu54 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 54) {a : Baseline.Address} (ha : Holds m .x6 a) :
    ∃ t, Executes [plain l.actualEntry 54 2] m t ∧ Updated s l.actualEntry m t 56 .x6 (a <<< 7) := by
  apply aluStep e fr pc (by decide) (.SHIFTIOP ((7), r 6, r 6, .SLLI)) rfl rfl .x6 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read6 (read_staged (b := l.actualEntry) (i := 54) (n := 2) ha (by decide))
  simp only [scalar, execute_SHIFTIOP, run_bind, run_pure, qa]
  rfl

theorem alu56 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 56) {a b : Baseline.Address} (ha : Holds m .x6 a) (hb : Holds m .x17 b) :
    ∃ t, Executes [plain l.actualEntry 56 2] m t ∧ Updated s l.actualEntry m t 58 .x6 (a + b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 17, r 6, r 6, .ADD)) rfl rfl .x6 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read6 (read_staged (b := l.actualEntry) (i := 56) (n := 2) ha (by decide))
  have qb := read17 (read_staged (b := l.actualEntry) (i := 56) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  rfl

theorem alu62 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 62) {a : Baseline.Address} (ha : Holds m .x7 a) :
    ∃ t, Executes [plain l.actualEntry 62 4] m t ∧ Updated s l.actualEntry m t 66 .x7 (a &&& 1) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((1), r 7, r 7, .ANDI)) rfl rfl .x7 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read7 (read_staged (b := l.actualEntry) (i := 62) (n := 4) ha (by decide))
  simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
  rfl

theorem alu82 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 82) {a : Baseline.Address} (ha : Holds m .x6 a) :
    ∃ t, Executes [plain l.actualEntry 82 4] m t ∧ Updated s l.actualEntry m t 86 .x13 (a + 24) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((24), r 6, r 13, .ADDI)) rfl rfl .x13 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read6 (read_staged (b := l.actualEntry) (i := 82) (n := 4) ha (by decide))
  simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
  rfl

theorem alu94 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 94) :
    ∃ t, Executes [plain l.actualEntry 94 2] m t ∧ Updated s l.actualEntry m t 96 .x10 (1) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((1), r 0, r 10, .ADDI)) rfl rfl .x10 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  simp only [scalar, execute_ITYPE, run_bind, run_pure, read0]
  rfl

theorem alu102 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 102) {a : Baseline.Address} (ha : Holds m .x11 a) :
    ∃ t, Executes [plain l.actualEntry 102 2] m t ∧ Updated s l.actualEntry m t 104 .x11 (a <<< 16) := by
  apply aluStep e fr pc (by decide) (.SHIFTIOP ((16), r 11, r 11, .SLLI)) rfl rfl .x11 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read11 (read_staged (b := l.actualEntry) (i := 102) (n := 2) ha (by decide))
  simp only [scalar, execute_SHIFTIOP, run_bind, run_pure, qa]
  rfl

theorem alu104 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 104) {a : Baseline.Address} (ha : Holds m .x11 a) :
    ∃ t, Executes [plain l.actualEntry 104 2] m t ∧ Updated s l.actualEntry m t 106 .x11 (a >>> 16) := by
  apply aluStep e fr pc (by decide) (.SHIFTIOP ((16), r 11, r 11, .SRLI)) rfl rfl .x11 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read11 (read_staged (b := l.actualEntry) (i := 104) (n := 2) ha (by decide))
  simp only [scalar, execute_SHIFTIOP, run_bind, run_pure, qa]
  rfl

theorem alu106 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 106) {a b : Baseline.Address} (ha : Holds m .x11 a) (hb : Holds m .x15 b) :
    ∃ t, Executes [plain l.actualEntry 106 4] m t ∧ Updated s l.actualEntry m t 110 .x10 (if a.toNat < b.toNat then 1 else 0) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 15, r 11, r 10, .SLTU)) rfl rfl .x10 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read11 (read_staged (b := l.actualEntry) (i := 106) (n := 4) ha (by decide))
  have qb := read15 (read_staged (b := l.actualEntry) (i := 106) (n := 4) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  have intLT : decide ((a.toNat : Int) < (b.toNat : Int)) = decide (a.toNat < b.toNat) := by simp
  simp only [zopz0zI_u, Sail.BitVec.toNatInt]
  erw [intLT]
  by_cases lt : a.toNat < b.toNat <;> simp only [lt, decide_true, decide_false, if_true, if_false] <;> rfl

theorem alu110 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 110) {b : Baseline.Address} (hb : Holds m .x10 b) :
    ∃ t, Executes [plain l.actualEntry 110 4] m t ∧ Updated s l.actualEntry m t 114 .x10 (0 - b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 10, r 0, r 10, .SUB)) rfl rfl .x10 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qb := read10 (read_staged (b := l.actualEntry) (i := 110) (n := 4) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, read0, qb]
  rfl

theorem alu114 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 114) {a b : Baseline.Address} (ha : Holds m .x11 a) (hb : Holds m .x15 b) :
    ∃ t, Executes [plain l.actualEntry 114 2] m t ∧ Updated s l.actualEntry m t 116 .x11 (a ^^^ b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 15, r 11, r 11, .XOR)) rfl rfl .x11 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read11 (read_staged (b := l.actualEntry) (i := 114) (n := 2) ha (by decide))
  have qb := read15 (read_staged (b := l.actualEntry) (i := 114) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  rfl

theorem alu116 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 116) {a b : Baseline.Address} (ha : Holds m .x11 a) (hb : Holds m .x10 b) :
    ∃ t, Executes [plain l.actualEntry 116 2] m t ∧ Updated s l.actualEntry m t 118 .x11 (a &&& b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 10, r 11, r 11, .AND)) rfl rfl .x11 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read11 (read_staged (b := l.actualEntry) (i := 116) (n := 2) ha (by decide))
  have qb := read10 (read_staged (b := l.actualEntry) (i := 116) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  rfl

theorem alu118 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 118) {a b : Baseline.Address} (ha : Holds m .x15 a) (hb : Holds m .x11 b) :
    ∃ t, Executes [plain l.actualEntry 118 2] m t ∧ Updated s l.actualEntry m t 120 .x15 (a ^^^ b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 11, r 15, r 15, .XOR)) rfl rfl .x15 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read15 (read_staged (b := l.actualEntry) (i := 118) (n := 2) ha (by decide))
  have qb := read11 (read_staged (b := l.actualEntry) (i := 118) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
  rfl

theorem alu120 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 120) {a : Baseline.Address} (ha : Holds m .x13 a) :
    ∃ t, Executes [plain l.actualEntry 120 2] m t ∧ Updated s l.actualEntry m t 122 .x13 (a + 16) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((16), r 13, r 13, .ADDI)) rfl rfl .x13 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read13 (read_staged (b := l.actualEntry) (i := 120) (n := 2) ha (by decide))
  simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
  rfl

theorem alu122 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 122) {a : Baseline.Address} (ha : Holds m .x7 a) :
    ∃ t, Executes [plain l.actualEntry 122 2] m t ∧ Updated s l.actualEntry m t 124 .x7 (a + (-1)) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((-1), r 7, r 7, .ADDI)) rfl rfl .x7 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read7 (read_staged (b := l.actualEntry) (i := 122) (n := 2) ha (by decide))
  simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
  rfl

theorem alu126 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 126) {a : Baseline.Address} (ha : Holds m .x6 a) :
    ∃ t, Executes [plain l.actualEntry 126 4] m t ∧ Updated s l.actualEntry m t 130 .x6 (a + 128) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((128), r 6, r 6, .ADDI)) rfl rfl .x6 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read6 (read_staged (b := l.actualEntry) (i := 126) (n := 4) ha (by decide))
  simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
  rfl

theorem alu134 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 134) {b : Baseline.Address} (hb : Holds m .x17 b) :
    ∃ t, Executes [plain l.actualEntry 134 2] m t ∧ Updated s l.actualEntry m t 136 .x6 (0 + b) := by
  apply aluStep e fr pc (by decide) (.RTYPE (r 17, r 0, r 6, .ADD)) rfl rfl .x6 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qb := read17 (read_staged (b := l.actualEntry) (i := 134) (n := 2) hb (by decide))
  simp only [scalar, execute_RTYPE, run_bind, run_pure, read0, qb]
  rfl

theorem alu136 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 136) {a : Baseline.Address} (ha : Holds m .x16 a) :
    ∃ t, Executes [plain l.actualEntry 136 2] m t ∧ Updated s l.actualEntry m t 138 .x16 (a + (-1)) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((-1), r 16, r 16, .ADDI)) rfl rfl .x16 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  have qa := read16 (read_staged (b := l.actualEntry) (i := 136) (n := 2) ha (by decide))
  simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
  rfl

theorem alu144 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 144) :
    ∃ t, Executes [plain l.actualEntry 144 2] m t ∧ Updated s l.actualEntry m t 146 .x10 (0) := by
  apply aluStep e fr pc (by decide) (.ITYPE ((0), r 0, r 10, .ADDI)) rfl rfl .x10 _ (by decide) (by decide)
    (by simp [ScratchRegister])
  simp only [scalar, execute_ITYPE, run_bind, run_pure, read0]
  rfl

end Quic.CryptoUnacked.RISCV64
