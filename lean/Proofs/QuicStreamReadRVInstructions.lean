import Proofs.QuicStreamReadRVScalar

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev At (base : Word) (m : RAMMachine) (i : Nat) : Prop :=
  m.regs.get? .PC = some (address base i)

abbrev Framed (s : Guest) (m : RAMMachine) : Prop :=
  ProtectedFrame s.footprint s.machine m

def advance (base : Word) (m : RAMMachine) (i n : Nat) (r : Register) (v : RegisterType r) : RAMMachine :=
  retired (put (staged base m i n) r v) (address base (i+n))

theorem advanceRead {base : Word} {m : RAMMachine} {i n : Nat} {r : Register} (v : RegisterType r)
    (away : r ≠ .PC) : (advance base m i n r v).regs.get? r = some v :=
  (read_put_other _ _ _ _ away).trans (read_put _ _ _)

theorem advanceKeep {base : Word} {m : RAMMachine} {i n : Nat} {r q : Register} (v : RegisterType r)
    (pc : q ≠ .PC) (next : q ≠ .nextPC) (away : q ≠ r) :
    (advance base m i n r v).regs.get? q = m.regs.get? q :=
  (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ away).trans (read_put_other _ _ _ _ next))

theorem branchKeep {base : Word} {m : RAMMachine} {i : Nat} {q : Register}
    (pc : q ≠ .PC) (next : q ≠ .nextPC) :
    (jump base m i).regs.get? q = m.regs.get? q :=
  (read_put_other _ _ _ _ pc).trans (read_put_other _ _ _ _ next)

private def ordinaryInstruction : instruction → Bool
  | .LOAD _ | .STORE _ => false
  | _ => true

private theorem observePlain {m : RAMMachine} {b : Word} {i n : Nat}
    (pc : At b m i) (ins : instruction) (h : ordinaryInstruction ins = true) :
    (observed (fetchWidth i n) ins).run m = .ok (plain b i n) m := by
  have readPC : (get_arch_pc ()).run m = .ok (address b i) m := run_read _ _ _ pc
  cases ins <;> simp_all [ordinaryInstruction, observed, run_map, plain]

theorem site0 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 0) {pointer loc : Word}
    (ptr : m.regs.get? .x13 = some pointer) (locEq : pointer + 16 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 0 2 loc 8] m
      (advance l.actualEntry m 0 2 .x15 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 0 2 (by decide) (by decide) pc (rvReg 13) (rvReg 15)
    16 .x15 (by decide) loc pointer locEq scope align rfl (read13 ptr)
    (read13 (read_staged ptr (by decide))) _ rfl

theorem site2 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 2) {pointer loc : Word}
    (ptr : m.regs.get? .x13 = some pointer) (locEq : pointer + 8 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 2 4 loc 8] m
      (advance l.actualEntry m 2 4 .x5 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 2 4 (by decide) (by decide) pc (rvReg 13) (rvReg 5)
    8 .x5 (by decide) loc pointer locEq scope align rfl (read13 ptr)
    (read13 (read_staged ptr (by decide))) _ rfl

theorem site6 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 6) {u v : Word}
    (hu : m.regs.get? .x5 = some u) (hv : m.regs.get? .x15 = some v) :
    Executes l.actualEntry [plain l.actualEntry 6 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 184 else 10)) :=
  branchStep e fr 6 184 4 (by decide) (by decide) (by decide) pc (178)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 5) (rvReg 15)
    u v rfl (read5 (read_staged hu (by decide))) (read15 (read_staged hv (by decide)))

theorem site10 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 10) {a b : Word}
    (ha : m.regs.get? .x5 = some a) (hb : m.regs.get? .x15 = some b) :
    Executes l.actualEntry [plain l.actualEntry 10 4] m
      (advance l.actualEntry m 10 4 .x5 (a - b)) := by
  apply step_value e fr 10 4 (by decide) (by decide) pc (.RTYPE (rvReg 15, rvReg 5, rvReg 5, .SUB)) rfl .x5 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read5 (read_staged (b := l.actualEntry) (i := 10) (n := 4) ha (by decide))
    have qb := read15 (read_staged (b := l.actualEntry) (i := 10) (n := 4) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site14 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 14) {pointer loc : Word}
    (ptr : m.regs.get? .x12 = some pointer) (locEq : pointer + 8 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 14 4 loc 8] m
      (advance l.actualEntry m 14 4 .x16 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 14 4 (by decide) (by decide) pc (rvReg 12) (rvReg 16)
    8 .x16 (by decide) loc pointer locEq scope align rfl (read12 ptr)
    (read12 (read_staged ptr (by decide))) _ rfl

theorem site18 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 18) {u v : Word}
    (hu : m.regs.get? .x5 = some u) (hv : m.regs.get? .x16 = some v) :
    Executes l.actualEntry [plain l.actualEntry 18 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 184 else 22)) :=
  branchStep e fr 18 184 4 (by decide) (by decide) (by decide) pc (166)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 5) (rvReg 16)
    u v rfl (read5 (read_staged hu (by decide))) (read16 (read_staged hv (by decide)))

theorem site22 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 22) {u : Word}
    (hu : m.regs.get? .x16 = some u) :
    Executes l.actualEntry [plain l.actualEntry 22 4] m
      (jump l.actualEntry m (if branchCond u 0 .BEQ then 188 else 26)) :=
  branchStep e fr 22 188 4 (by decide) (by decide) (by decide) pc (166)
    (branchTarget _ _ _ _ (by decide)) .BEQ (by simp) (rvReg 16) (rvReg 0)
    u 0 rfl (read16 (read_staged hu (by decide))) (read0 _)

theorem site26 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 26) {a b : Word}
    (ha : m.regs.get? .x14 = some a) (hb : m.regs.get? .x15 = some b) :
    Executes l.actualEntry [plain l.actualEntry 26 2] m
      (advance l.actualEntry m 26 2 .x14 (a + b)) := by
  apply step_value e fr 26 2 (by decide) (by decide) pc (.RTYPE (rvReg 15, rvReg 14, rvReg 14, .ADD)) rfl .x14 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read14 (read_staged (b := l.actualEntry) (i := 26) (n := 2) ha (by decide))
    have qb := read15 (read_staged (b := l.actualEntry) (i := 26) (n := 2) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site28 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 28) {pointer loc : Word}
    (ptr : m.regs.get? .x12 = some pointer) (locEq : pointer + 0 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 28 2 loc 8] m
      (advance l.actualEntry m 28 2 .x15 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 28 2 (by decide) (by decide) pc (rvReg 12) (rvReg 15)
    0 .x15 (by decide) loc pointer locEq scope align rfl (read12 ptr)
    (read12 (read_staged ptr (by decide))) _ rfl

theorem site30 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 30) {pointer loc : Word}
    (ptr : m.regs.get? .x13 = some pointer) (locEq : pointer + 0 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 30 2 loc 8] m
      (advance l.actualEntry m 30 2 .x13 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 30 2 (by decide) (by decide) pc (rvReg 13) (rvReg 13)
    0 .x13 (by decide) loc pointer locEq scope align rfl (read13 ptr)
    (read13 (read_staged ptr (by decide))) _ rfl

theorem site32 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 32) {pointer loc : Word}
    (ptr : m.regs.get? .x10 = some pointer) (locEq : pointer + 96 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 32 4 loc 8] m
      (advance l.actualEntry m 32 4 .x5 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 32 4 (by decide) (by decide) pc (rvReg 10) (rvReg 5)
    96 .x5 (by decide) loc pointer locEq scope align rfl (read10 ptr)
    (read10 (read_staged ptr (by decide))) _ rfl

theorem site36 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 36) {a : Word}
    (ha : m.regs.get? .x5 = some a) :
    Executes l.actualEntry [plain l.actualEntry 36 4] m
      (advance l.actualEntry m 36 4 .x6 (a >>> (62))) := by
  apply step_value e fr 36 4 (by decide) (by decide) pc (.SHIFTIOP (62, rvReg 5, rvReg 6, .SRLI)) rfl .x6 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read5 (read_staged (b := l.actualEntry) (i := 36) (n := 4) ha (by decide))
    simp only [scalar, execute_SHIFTIOP, run_bind, run_pure, qa]
    rfl

theorem site40 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 40) {u : Word}
    (hu : m.regs.get? .x6 = some u) :
    Executes l.actualEntry [plain l.actualEntry 40 4] m
      (jump l.actualEntry m (if branchCond u 0 .BNE then 180 else 44)) :=
  branchStep e fr 40 180 4 (by decide) (by decide) (by decide) pc (140)
    (branchTarget _ _ _ _ (by decide)) .BNE (by simp) (rvReg 6) (rvReg 0)
    u 0 rfl (read6 (read_staged hu (by decide))) (read0 _)

theorem site44 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 44) {u v : Word}
    (hu : m.regs.get? .x5 = some u) (hv : m.regs.get? .x15 = some v) :
    Executes l.actualEntry [plain l.actualEntry 44 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 180 else 48)) :=
  branchStep e fr 44 180 4 (by decide) (by decide) (by decide) pc (136)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 5) (rvReg 15)
    u v rfl (read5 (read_staged hu (by decide))) (read15 (read_staged hv (by decide)))

theorem site48 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 48) {a b : Word}
    (ha : m.regs.get? .x5 = some a) (hb : m.regs.get? .x15 = some b) :
    Executes l.actualEntry [plain l.actualEntry 48 4] m
      (advance l.actualEntry m 48 4 .x5 (a - b)) := by
  apply step_value e fr 48 4 (by decide) (by decide) pc (.RTYPE (rvReg 15, rvReg 5, rvReg 5, .SUB)) rfl .x5 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read5 (read_staged (b := l.actualEntry) (i := 48) (n := 4) ha (by decide))
    have qb := read15 (read_staged (b := l.actualEntry) (i := 48) (n := 4) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site52 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 52) {u v : Word}
    (hu : m.regs.get? .x5 = some u) (hv : m.regs.get? .x16 = some v) :
    Executes l.actualEntry [plain l.actualEntry 52 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 180 else 56)) :=
  branchStep e fr 52 180 4 (by decide) (by decide) (by decide) pc (128)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 5) (rvReg 16)
    u v rfl (read5 (read_staged hu (by decide))) (read16 (read_staged hv (by decide)))

theorem site56 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 56) {pointer loc : Word}
    (ptr : m.regs.get? .x10 = some pointer) (locEq : pointer + 88 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 56 4 loc 8] m
      (advance l.actualEntry m 56 4 .x6 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 56 4 (by decide) (by decide) pc (rvReg 10) (rvReg 6)
    88 .x6 (by decide) loc pointer locEq scope align rfl (read10 ptr)
    (read10 (read_staged ptr (by decide))) _ rfl

theorem site60 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 60) {u v : Word}
    (hu : m.regs.get? .x15 = some u) (hv : m.regs.get? .x6 = some v) :
    Executes l.actualEntry [plain l.actualEntry 60 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 180 else 64)) :=
  branchStep e fr 60 180 4 (by decide) (by decide) (by decide) pc (120)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 15) (rvReg 6)
    u v rfl (read15 (read_staged hu (by decide))) (read6 (read_staged hv (by decide)))

theorem site64 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 64) {a b : Word}
    (ha : m.regs.get? .x15 = some a) (hb : m.regs.get? .x6 = some b) :
    Executes l.actualEntry [plain l.actualEntry 64 4] m
      (advance l.actualEntry m 64 4 .x15 (a - b)) := by
  apply step_value e fr 64 4 (by decide) (by decide) pc (.RTYPE (rvReg 6, rvReg 15, rvReg 15, .SUB)) rfl .x15 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read15 (read_staged (b := l.actualEntry) (i := 64) (n := 4) ha (by decide))
    have qb := read6 (read_staged (b := l.actualEntry) (i := 64) (n := 4) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site68 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 68) {a b : Word}
    (ha : m.regs.get? .x5 = some a) (hb : m.regs.get? .x15 = some b) :
    Executes l.actualEntry [plain l.actualEntry 68 2] m
      (advance l.actualEntry m 68 2 .x5 (a + b)) := by
  apply step_value e fr 68 2 (by decide) (by decide) pc (.RTYPE (rvReg 15, rvReg 5, rvReg 5, .ADD)) rfl .x5 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read5 (read_staged (b := l.actualEntry) (i := 68) (n := 2) ha (by decide))
    have qb := read15 (read_staged (b := l.actualEntry) (i := 68) (n := 2) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site70 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 70) {u v : Word}
    (hu : m.regs.get? .x13 = some u) (hv : m.regs.get? .x5 = some v) :
    Executes l.actualEntry [plain l.actualEntry 70 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 180 else 74)) :=
  branchStep e fr 70 180 4 (by decide) (by decide) (by decide) pc (110)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 13) (rvReg 5)
    u v rfl (read13 (read_staged hu (by decide))) (read5 (read_staged hv (by decide)))

theorem site74 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 74) :
    Executes l.actualEntry [plain l.actualEntry 74 2] m
      (advance l.actualEntry m 74 2 .x6 ((16))) := by
  apply step_value e fr 74 2 (by decide) (by decide) pc (.ITYPE (16, rvReg 0, rvReg 6, .ADDI)) rfl .x6 _ (by decide)
  · exact observePlain pc _ rfl
  · simp only [scalar, execute_ITYPE, run_bind, run_pure, read0]
    rfl

theorem site76 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 76) {u v : Word}
    (hu : m.regs.get? .x13 = some u) (hv : m.regs.get? .x6 = some v) :
    Executes l.actualEntry [plain l.actualEntry 76 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 180 else 80)) :=
  branchStep e fr 76 180 4 (by decide) (by decide) (by decide) pc (104)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 13) (rvReg 6)
    u v rfl (read13 (read_staged hu (by decide))) (read6 (read_staged hv (by decide)))

theorem site80 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 80) {a b : Word}
    (ha : m.regs.get? .x13 = some a) (hb : m.regs.get? .x6 = some b) :
    Executes l.actualEntry [plain l.actualEntry 80 4] m
      (advance l.actualEntry m 80 4 .x13 (a - b)) := by
  apply step_value e fr 80 4 (by decide) (by decide) pc (.RTYPE (rvReg 6, rvReg 13, rvReg 13, .SUB)) rfl .x13 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read13 (read_staged (b := l.actualEntry) (i := 80) (n := 4) ha (by decide))
    have qb := read6 (read_staged (b := l.actualEntry) (i := 80) (n := 4) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site84 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 84) {pointer loc : Word}
    (ptr : m.regs.get? .x10 = some pointer) (locEq : pointer + 72 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 84 4 loc 8] m
      (advance l.actualEntry m 84 4 .x17 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 84 4 (by decide) (by decide) pc (rvReg 10) (rvReg 17)
    72 .x17 (by decide) loc pointer locEq scope align rfl (read10 ptr)
    (read10 (read_staged ptr (by decide))) _ rfl

theorem site88 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 88) {b : Word}
    (hb : m.regs.get? .x5 = some b) :
    Executes l.actualEntry [plain l.actualEntry 88 2] m
      (advance l.actualEntry m 88 2 .x10 (b)) := by
  apply step_value e fr 88 2 (by decide) (by decide) pc (.RTYPE (rvReg 5, rvReg 0, rvReg 10, .ADD)) rfl .x10 _ (by decide)
  · exact observePlain pc _ rfl
  · have qb := read5 (read_staged (b := l.actualEntry) (i := 88) (n := 2) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, read0, qb]
    erw [BitVec.zero_add]
    rfl

theorem site90 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 90) {u : Word}
    (hu : m.regs.get? .x17 = some u) :
    Executes l.actualEntry [plain l.actualEntry 90 4] m
      (jump l.actualEntry m (if branchCond u 0 .BEQ then 178 else 94)) :=
  branchStep e fr 90 178 4 (by decide) (by decide) (by decide) pc (88)
    (branchTarget _ _ _ _ (by decide)) .BEQ (by simp) (rvReg 17) (rvReg 0)
    u 0 rfl (read17 (read_staged hu (by decide))) (read0 _)

theorem site94 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 94) {a : Word}
    (ha : m.regs.get? .x17 = some a) :
    Executes l.actualEntry [plain l.actualEntry 94 4] m
      (advance l.actualEntry m 94 4 .x5 (a &&& (7))) := by
  apply step_value e fr 94 4 (by decide) (by decide) pc (.ITYPE (7, rvReg 17, rvReg 5, .ANDI)) rfl .x5 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read17 (read_staged (b := l.actualEntry) (i := 94) (n := 4) ha (by decide))
    simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
    rfl

theorem site98 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 98) {u : Word}
    (hu : m.regs.get? .x5 = some u) :
    Executes l.actualEntry [plain l.actualEntry 98 4] m
      (jump l.actualEntry m (if branchCond u 0 .BNE then 180 else 102)) :=
  branchStep e fr 98 180 4 (by decide) (by decide) (by decide) pc (82)
    (branchTarget _ _ _ _ (by decide)) .BNE (by simp) (rvReg 5) (rvReg 0)
    u 0 rfl (read5 (read_staged hu (by decide))) (read0 _)

theorem site102 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 102) {u v : Word}
    (hu : m.regs.get? .x13 = some u) (hv : m.regs.get? .x17 = some v) :
    Executes l.actualEntry [plain l.actualEntry 102 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 180 else 106)) :=
  branchStep e fr 102 180 4 (by decide) (by decide) (by decide) pc (78)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 13) (rvReg 17)
    u v rfl (read13 (read_staged hu (by decide))) (read17 (read_staged hv (by decide)))

theorem site106 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 106) {a b : Word}
    (ha : m.regs.get? .x13 = some a) (hb : m.regs.get? .x17 = some b) :
    Executes l.actualEntry [plain l.actualEntry 106 4] m
      (advance l.actualEntry m 106 4 .x5 (a - b)) := by
  apply step_value e fr 106 4 (by decide) (by decide) pc (.RTYPE (rvReg 17, rvReg 13, rvReg 5, .SUB)) rfl .x5 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read13 (read_staged (b := l.actualEntry) (i := 106) (n := 4) ha (by decide))
    have qb := read17 (read_staged (b := l.actualEntry) (i := 106) (n := 4) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site110 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 110) {a b : Word}
    (ha : m.regs.get? .x11 = some a) (hb : m.regs.get? .x17 = some b) :
    Executes l.actualEntry [plain l.actualEntry 110 4] m
      (advance l.actualEntry m 110 4 .x6 (a + b)) := by
  apply step_value e fr 110 4 (by decide) (by decide) pc (.RTYPE (rvReg 17, rvReg 11, rvReg 6, .ADD)) rfl .x6 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read11 (read_staged (b := l.actualEntry) (i := 110) (n := 4) ha (by decide))
    have qb := read17 (read_staged (b := l.actualEntry) (i := 110) (n := 4) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site114 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 114) {pointer loc : Word}
    (ptr : m.regs.get? .x6 = some pointer) (locEq : pointer + 8 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 114 4 loc 8] m
      (advance l.actualEntry m 114 4 .x12 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 114 4 (by decide) (by decide) pc (rvReg 6) (rvReg 12)
    8 .x12 (by decide) loc pointer locEq scope align rfl (read6 ptr)
    (read6 (read_staged ptr (by decide))) _ rfl

theorem site118 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 118) {u : Word}
    (hu : m.regs.get? .x12 = some u) :
    Executes l.actualEntry [plain l.actualEntry 118 2] m
      (jump l.actualEntry m (if branchCond u 0 .BEQ then 180 else 120)) :=
  branchStep e fr 118 180 2 (by decide) (by decide) (by decide) pc (62)
    (branchTarget _ _ _ _ (by decide)) .BEQ (by simp) (rvReg 12) (rvReg 0)
    u 0 rfl (read12 (read_staged hu (by decide))) (read0 _)

theorem site120 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 120) {u v : Word}
    (hu : m.regs.get? .x5 = some u) (hv : m.regs.get? .x12 = some v) :
    Executes l.actualEntry [plain l.actualEntry 120 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 180 else 124)) :=
  branchStep e fr 120 180 4 (by decide) (by decide) (by decide) pc (60)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 5) (rvReg 12)
    u v rfl (read5 (read_staged hu (by decide))) (read12 (read_staged hv (by decide)))

theorem site124 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 124) {u v : Word}
    (hu : m.regs.get? .x10 = some u) (hv : m.regs.get? .x12 = some v) :
    Executes l.actualEntry [plain l.actualEntry 124 4] m
      (jump l.actualEntry m (if branchCond u v .BLTU then 180 else 128)) :=
  branchStep e fr 124 180 4 (by decide) (by decide) (by decide) pc (56)
    (branchTarget _ _ _ _ (by decide)) .BLTU (by simp) (rvReg 10) (rvReg 12)
    u v rfl (read10 (read_staged hu (by decide))) (read12 (read_staged hv (by decide)))

theorem site128 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 128) {a b : Word}
    (ha : m.regs.get? .x10 = some a) (hb : m.regs.get? .x12 = some b) :
    Executes l.actualEntry [plain l.actualEntry 128 2] m
      (advance l.actualEntry m 128 2 .x10 (a - b)) := by
  apply step_value e fr 128 2 (by decide) (by decide) pc (.RTYPE (rvReg 12, rvReg 10, rvReg 10, .SUB)) rfl .x10 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read10 (read_staged (b := l.actualEntry) (i := 128) (n := 2) ha (by decide))
    have qb := read12 (read_staged (b := l.actualEntry) (i := 128) (n := 2) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site130 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 130) {pointer loc : Word}
    (ptr : m.regs.get? .x6 = some pointer) (locEq : pointer + 0 = loc)
    (scope : ReadScope (key l s) loc 8) (align : loc.toNat % 8 = 0) :
    Executes l.actualEntry [readAt l.actualEntry 130 4 loc 8] m
      (advance l.actualEntry m 130 4 .x17 (mappedBytes (view s m) loc 8)) :=
  loadWordStep e fr 130 4 (by decide) (by decide) pc (rvReg 6) (rvReg 17)
    0 .x17 (by decide) loc pointer locEq scope align rfl (read6 ptr)
    (read6 (read_staged ptr (by decide))) _ rfl

theorem site134 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 134) {u v : Word}
    (hu : m.regs.get? .x15 = some u) (hv : m.regs.get? .x12 = some v) :
    Executes l.actualEntry [plain l.actualEntry 134 4] m
      (jump l.actualEntry m (if branchCond u v .BGEU then 174 else 138)) :=
  branchStep e fr 134 174 4 (by decide) (by decide) (by decide) pc (40)
    (branchTarget _ _ _ _ (by decide)) .BGEU (by simp) (rvReg 15) (rvReg 12)
    u v rfl (read15 (read_staged hu (by decide))) (read12 (read_staged hv (by decide)))

theorem site138 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 138) {u : Word}
    (hu : m.regs.get? .x16 = some u) :
    Executes l.actualEntry [plain l.actualEntry 138 4] m
      (jump l.actualEntry m (if branchCond u 0 .BEQ then 90 else 142)) :=
  branchStep e fr 138 90 4 (by decide) (by decide) (by decide) pc (-48)
    (branchTarget _ _ _ _ (by decide)) .BEQ (by simp) (rvReg 16) (rvReg 0)
    u 0 rfl (read16 (read_staged hu (by decide))) (read0 _)

theorem site142 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 142) {a : Word}
    (ha : m.regs.get? .x6 = some a) :
    Executes l.actualEntry [plain l.actualEntry 142 2] m
      (advance l.actualEntry m 142 2 .x6 (a + (16))) := by
  apply step_value e fr 142 2 (by decide) (by decide) pc (.ITYPE (16, rvReg 6, rvReg 6, .ADDI)) rfl .x6 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read6 (read_staged (b := l.actualEntry) (i := 142) (n := 2) ha (by decide))
    simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
    rfl

theorem site144 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 144) {a b : Word}
    (ha : m.regs.get? .x6 = some a) (hb : m.regs.get? .x15 = some b) :
    Executes l.actualEntry [plain l.actualEntry 144 2] m
      (advance l.actualEntry m 144 2 .x6 (a + b)) := by
  apply step_value e fr 144 2 (by decide) (by decide) pc (.RTYPE (rvReg 15, rvReg 6, rvReg 6, .ADD)) rfl .x6 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read6 (read_staged (b := l.actualEntry) (i := 144) (n := 2) ha (by decide))
    have qb := read15 (read_staged (b := l.actualEntry) (i := 144) (n := 2) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site146 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 146) {a b : Word}
    (ha : m.regs.get? .x12 = some a) (hb : m.regs.get? .x15 = some b) :
    Executes l.actualEntry [plain l.actualEntry 146 2] m
      (advance l.actualEntry m 146 2 .x12 (a - b)) := by
  apply step_value e fr 146 2 (by decide) (by decide) pc (.RTYPE (rvReg 15, rvReg 12, rvReg 12, .SUB)) rfl .x12 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read12 (read_staged (b := l.actualEntry) (i := 146) (n := 2) ha (by decide))
    have qb := read15 (read_staged (b := l.actualEntry) (i := 146) (n := 2) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site148 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 148) {pointer loc : Word}
    (ptr : m.regs.get? .x6 = some pointer) (locEq : pointer + 0 = loc)
    (scope : ReadScope (key l s) loc 1)  :
    Executes l.actualEntry [readAt l.actualEntry 148 4 loc 1] m
      (advance l.actualEntry m 148 4 .x5 ((mappedBytes (view s m) loc 1).setWidth 64)) :=
  loadByteStep e fr 148 4 (by decide) (by decide) pc (rvReg 6) (rvReg 5)
    0 .x5 (by decide) loc pointer locEq scope rfl (read6 ptr)
    (read6 (read_staged ptr (by decide))) _ rfl

theorem site152 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 152) {pointer loc data : Word}
    (ptr : m.regs.get? .x14 = some pointer) (held : m.regs.get? .x5 = some data)
    (locEq : pointer + 0 = loc) (dst : (destinationRegion (key l s)).Contains loc) :
    Executes l.actualEntry [writeAt l.actualEntry 152 4 loc] m
      (retired (patchRAM (staged l.actualEntry m 152 4) (s.physicalAt loc) (data.setWidth 8))
        (address l.actualEntry (152 + 4))) :=
  storeByteStep e fr 152 4 (by decide) (by decide) pc (rvReg 14) (rvReg 5) 0 loc pointer data
    locEq dst rfl (read14 ptr) (read14 (read_staged ptr (by decide))) (read5 (read_staged held (by decide)))

theorem site156 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 156) {a : Word}
    (ha : m.regs.get? .x6 = some a) :
    Executes l.actualEntry [plain l.actualEntry 156 2] m
      (advance l.actualEntry m 156 2 .x6 (a + (1))) := by
  apply step_value e fr 156 2 (by decide) (by decide) pc (.ITYPE (1, rvReg 6, rvReg 6, .ADDI)) rfl .x6 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read6 (read_staged (b := l.actualEntry) (i := 156) (n := 2) ha (by decide))
    simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
    rfl

theorem site158 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 158) {a : Word}
    (ha : m.regs.get? .x14 = some a) :
    Executes l.actualEntry [plain l.actualEntry 158 2] m
      (advance l.actualEntry m 158 2 .x14 (a + (1))) := by
  apply step_value e fr 158 2 (by decide) (by decide) pc (.ITYPE (1, rvReg 14, rvReg 14, .ADDI)) rfl .x14 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read14 (read_staged (b := l.actualEntry) (i := 158) (n := 2) ha (by decide))
    simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
    rfl

theorem site160 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 160) {a : Word}
    (ha : m.regs.get? .x16 = some a) :
    Executes l.actualEntry [plain l.actualEntry 160 2] m
      (advance l.actualEntry m 160 2 .x16 (a + (-1))) := by
  apply step_value e fr 160 2 (by decide) (by decide) pc (.ITYPE ((-1), rvReg 16, rvReg 16, .ADDI)) rfl .x16 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read16 (read_staged (b := l.actualEntry) (i := 160) (n := 2) ha (by decide))
    simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
    rfl

theorem site162 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 162) {u : Word}
    (hu : m.regs.get? .x16 = some u) :
    Executes l.actualEntry [plain l.actualEntry 162 4] m
      (jump l.actualEntry m (if branchCond u 0 .BEQ then 170 else 166)) :=
  branchStep e fr 162 170 4 (by decide) (by decide) (by decide) pc (8)
    (branchTarget _ _ _ _ (by decide)) .BEQ (by simp) (rvReg 16) (rvReg 0)
    u 0 rfl (read16 (read_staged hu (by decide))) (read0 _)

theorem site166 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 166) {a : Word}
    (ha : m.regs.get? .x12 = some a) :
    Executes l.actualEntry [plain l.actualEntry 166 2] m
      (advance l.actualEntry m 166 2 .x12 (a + (-1))) := by
  apply step_value e fr 166 2 (by decide) (by decide) pc (.ITYPE ((-1), rvReg 12, rvReg 12, .ADDI)) rfl .x12 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read12 (read_staged (b := l.actualEntry) (i := 166) (n := 2) ha (by decide))
    simp only [scalar, execute_ITYPE, run_bind, run_pure, qa]
    rfl

theorem site168 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 168) {u : Word}
    (hu : m.regs.get? .x12 = some u) :
    Executes l.actualEntry [plain l.actualEntry 168 2] m
      (jump l.actualEntry m (if branchCond u 0 .BNE then 148 else 170)) :=
  branchStep e fr 168 148 2 (by decide) (by decide) (by decide) pc (-20)
    (branchTarget _ _ _ _ (by decide)) .BNE (by simp) (rvReg 12) (rvReg 0)
    u 0 rfl (read12 (read_staged hu (by decide))) (read0 _)

theorem site170 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 170) :
    Executes l.actualEntry [plain l.actualEntry 170 2] m
      (advance l.actualEntry m 170 2 .x15 ((0))) := by
  apply step_value e fr 170 2 (by decide) (by decide) pc (.ITYPE (0, rvReg 0, rvReg 15, .ADDI)) rfl .x15 _ (by decide)
  · exact observePlain pc _ rfl
  · simp only [scalar, execute_ITYPE, run_bind, run_pure, read0]
    rfl

theorem site172 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 172) :
    Executes l.actualEntry [plain l.actualEntry 172 2] m (jump l.actualEntry m 90) :=
  jumpStep e fr 172 90 2 (by decide) (by decide) (by decide) pc (-82)
    (by simp only [address, BitVec.add_assoc]; congr 1 <;> decide) rfl

theorem site174 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 174) {a b : Word}
    (ha : m.regs.get? .x15 = some a) (hb : m.regs.get? .x12 = some b) :
    Executes l.actualEntry [plain l.actualEntry 174 2] m
      (advance l.actualEntry m 174 2 .x15 (a - b)) := by
  apply step_value e fr 174 2 (by decide) (by decide) pc (.RTYPE (rvReg 12, rvReg 15, rvReg 15, .SUB)) rfl .x15 _ (by decide)
  · exact observePlain pc _ rfl
  · have qa := read15 (read_staged (b := l.actualEntry) (i := 174) (n := 2) ha (by decide))
    have qb := read12 (read_staged (b := l.actualEntry) (i := 174) (n := 2) hb (by decide))
    simp only [scalar, execute_RTYPE, run_bind, run_pure, qa, qb]
    rfl

theorem site176 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 176) :
    Executes l.actualEntry [plain l.actualEntry 176 2] m (jump l.actualEntry m 90) :=
  jumpStep e fr 176 90 2 (by decide) (by decide) (by decide) pc (-86)
    (by simp only [address, BitVec.add_assoc]; congr 1 <;> decide) rfl

theorem site178 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 178) {u : Word}
    (hu : m.regs.get? .x10 = some u) :
    Executes l.actualEntry [plain l.actualEntry 178 2] m
      (jump l.actualEntry m (if branchCond u 0 .BEQ then 188 else 180)) :=
  branchStep e fr 178 188 2 (by decide) (by decide) (by decide) pc (10)
    (branchTarget _ _ _ _ (by decide)) .BEQ (by simp) (rvReg 10) (rvReg 0)
    u 0 rfl (read10 (read_staged hu (by decide))) (read0 _)

theorem site180 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 180) :
    Executes l.actualEntry [plain l.actualEntry 180 2] m
      (advance l.actualEntry m 180 2 .x10 ((2))) := by
  apply step_value e fr 180 2 (by decide) (by decide) pc (.ITYPE (2, rvReg 0, rvReg 10, .ADDI)) rfl .x10 _ (by decide)
  · exact observePlain pc _ rfl
  · simp only [scalar, execute_ITYPE, run_bind, run_pure, read0]
    rfl

theorem site182 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 182) :
    Executes l.actualEntry [plain l.actualEntry 182 2] m
      (retired (put m .nextPC (continuation l)) (continuation l)) :=
  retStep e fr (by decide) rfl pc

theorem site184 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 184) :
    Executes l.actualEntry [plain l.actualEntry 184 2] m
      (advance l.actualEntry m 184 2 .x10 ((1))) := by
  apply step_value e fr 184 2 (by decide) (by decide) pc (.ITYPE (1, rvReg 0, rvReg 10, .ADDI)) rfl .x10 _ (by decide)
  · exact observePlain pc _ rfl
  · simp only [scalar, execute_ITYPE, run_bind, run_pure, read0]
    rfl

theorem site186 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 186) :
    Executes l.actualEntry [plain l.actualEntry 186 2] m
      (retired (put m .nextPC (continuation l)) (continuation l)) :=
  retStep e fr (by decide) rfl pc

theorem site188 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 188) :
    Executes l.actualEntry [plain l.actualEntry 188 2] m
      (advance l.actualEntry m 188 2 .x10 ((0))) := by
  apply step_value e fr 188 2 (by decide) (by decide) pc (.ITYPE (0, rvReg 0, rvReg 10, .ADDI)) rfl .x10 _ (by decide)
  · exact observePlain pc _ rfl
  · simp only [scalar, execute_ITYPE, run_bind, run_pure, read0]
    rfl

theorem site190 {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) (pc : At l.actualEntry m 190) :
    Executes l.actualEntry [plain l.actualEntry 190 2] m
      (retired (put m .nextPC (continuation l)) (continuation l)) :=
  retStep e fr (by decide) rfl pc

end Quic.StreamRead.RISCV64
