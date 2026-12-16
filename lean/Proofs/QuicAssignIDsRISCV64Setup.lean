import Proofs.RISCV64ResidentWord
import Proofs.QuicAssignIDsRISCV64Scalar
import Proofs.QuicAssignIDsAccess

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def update (b : Baseline.Address) (m : RAMMachine) (i n : Nat) (reg : Register)
    (v : RegisterType reg) : RAMMachine :=
  retired (put (staged b m i n) reg v) (address b (i+n))

macro "id_regs" : tactic => `(tactic|
  (simp (config := {zetaDelta := true, failIfUnchanged := false}) only [update, retired, staged, jump, regsPatch]
   repeat first | rw [regsPatch] | rw [read_put_other _ _ _ _ (by decide)] | rw [read_put]
   try (first | assumption | rfl)))

theorem updateFrame {s : Guest} {m : RAMMachine} {base : Baseline.Address} {i n : Nat}
    (fr : ResidentFrame s.footprint s.machine m) (rg : Register) (v : RegisterType rg)
    (scratch : ScratchRegister rg) :
    ResidentFrame s.footprint s.machine (update base m i n rg v) :=
  afterValue fr rg v scratch

theorem observedPlain {m : RAMMachine} {base : Baseline.Address} {i n : Nat} {ins : instruction}
    (pc : m.regs.get? .PC = some (address base i))
    (noData : ∀ w, observed w ins = (do
      let here ← get_arch_pc ()
      pure ⟨here,w,none,none⟩)) :
    (observed (fetchWidth i n) ins).run m = .ok (plain base i n) m := by
  rw [noData]
  simp only [run_bind, run_read m .PC _ pc, get_arch_pc, run_pure, plain]

def setupTrace (base : Baseline.Address) (b : Layout) : List Access :=
  [readAt base 0 2 b.offset, plain base 2 2, readAt base 4 4 (address b.state streamTableOffset),
   plain base 8 2, readAt base 10 2 (address b.conn roleOffset),
   plain base 12 2, plain base 14 2, plain base 16 2,
   readAt base 18 2 b.openedWord, readAt base 20 2 (address b.conn peerLimitOffset),
   plain base 22 4, plain base 26 2]

structure LoopRegs (m : RAMMachine) (b : Layout) (server : Bool) (opened limit : Nat) : Prop where
  biased : m.regs.get? .x11 = some (address b.conn 2048)
  table : m.regs.get? .x12 = some (address b.state b.streamOffset)
  count : m.regs.get? .x13 = some (BitVec.ofNat 64 opened)
  peer : m.regs.get? .x14 = some (BitVec.ofNat 64 limit)
  role : m.regs.get? .x15 = some (enabled server)
  stride : m.regs.get? .x17 = some 352
  sentinel : m.regs.get? .x7 = some noID

theorem setup {l : Load .linuxRV} {s : Guest} (entry : Loaded l s) :
    ∃ t, Executes (setupTrace l.actualEntry s.layout) s.machine t ∧
      t.regs.get? .PC = some (address l.actualEntry 28) ∧
      ResidentFrame s.footprint s.machine t ∧ t.mem = s.machine.mem ∧
      LoopRegs t s.layout s.input.server s.input.opened s.input.peerLimit.val := by
  let base := l.actualEntry
  let b := s.layout
  let m := s.machine
  have f0 : ResidentFrame s.footprint s.machine m := resident_refl _ _
  have pc0 : m.regs.get? .PC = some (address base 0) := by simpa [address, base] using entry.atPC
  have loc : m.regs.get? .x11 = some b.offset := entry.argLocator
  have state : m.regs.get? .x10 = some b.state := entry.argState
  let q1 := update base m 0 2 .x11 (BitVec.ofNat 64 b.connOffset)
  have f1 : ResidentFrame s.footprint s.machine q1 := updateFrame f0 .x11 _ (by simp [ScratchRegister])
  have lr0 : m.regs.get? .x11 = some (b.offset) := by id_regs
  have read0 : mappedBytes (liveMapping s m) (b.offset) 8 = BitVec.ofNat 64 b.connOffset := entry.layout.locatorWord
  have w0 : Executes [readAt base 0 2 (b.offset)] m q1 := by
    apply loadStep entry f0 0 2 (by decide) (by decide) pc0 (r 11) (r 11) 0
      .x11 (by decide) (b.offset) (b.offset) (by exact BitVec.add_zero _)
      (readFixed _ (by simp [key, publicKey, b])) rfl
      (read11 lr0) (read11 (read_staged lr0 (by decide))) (BitVec.ofNat 64 b.connOffset)
    rw [read0]
    rfl
  let q2 := update base q1 2 2 .x11 (b.conn)
  have f2 : ResidentFrame s.footprint s.machine q2 := updateFrame f1 .x11 _ (by simp [ScratchRegister])
  have pc1 : q1.regs.get? .PC = some (address base 2) := by id_regs
  have w1 : Executes [plain base 2 2] q1 q2 := by
    apply step_value entry f1 2 2 (by decide) (by decide) pc1 (.RTYPE (r 10,r 11,r 11,.ADD))
      rfl .x11 (b.conn) (by decide)
    · exact observedPlain pc1 (fun _ => rfl)
    · have left := read11 (read_staged (b := base) (i := 2) (n := 2)
        (show q1.regs.get? .x11 = some (BitVec.ofNat 64 b.connOffset) by id_regs) (by decide))
      have right := read10 (read_staged (b := base) (i := 2) (n := 2)
        (show q1.regs.get? .x10 = some (b.state) by id_regs) (by decide))
      simp only [base] at left right
      simp only [scalar, execute_RTYPE, run_bind, left, right, run_pure, RETIRE_SUCCESS]
      congr 1
      rw [BitVec.add_comm]
      rfl
  let q3 := update base q2 4 4 .x12 (BitVec.ofNat 64 b.streamOffset)
  have f3 : ResidentFrame s.footprint s.machine q3 := updateFrame f2 .x12 _ (by simp [ScratchRegister])
  have pc2 : q2.regs.get? .PC = some (address base 4) := by id_regs
  have lr2 : q2.regs.get? .x10 = some (b.state) := by id_regs
  have read2 : mappedBytes (liveMapping s q2) (address b.state streamTableOffset) 8 = BitVec.ofNat 64 b.streamOffset := entry.layout.streamTableWord
  have w2 : Executes [readAt base 4 4 (address b.state streamTableOffset)] q2 q3 := by
    apply loadStep entry f2 4 4 (by decide) (by decide) pc2 (r 10) (r 12) 928
      .x12 (by decide) (address b.state streamTableOffset) (b.state) (by rfl)
      (readFixed _ (by simp [key, publicKey, b])) rfl
      (read10 lr2) (read10 (read_staged lr2 (by decide))) (BitVec.ofNat 64 b.streamOffset)
    rw [read2]
    rfl
  let q4 := update base q3 8 2 .x12 (address b.state b.streamOffset)
  have f4 : ResidentFrame s.footprint s.machine q4 := updateFrame f3 .x12 _ (by simp [ScratchRegister])
  have pc3 : q3.regs.get? .PC = some (address base 8) := by id_regs
  have w3 : Executes [plain base 8 2] q3 q4 := by
    apply step_value entry f3 8 2 (by decide) (by decide) pc3 (.RTYPE (r 10,r 12,r 12,.ADD))
      rfl .x12 (address b.state b.streamOffset) (by decide)
    · exact observedPlain pc3 (fun _ => rfl)
    · have left := read12 (read_staged (b := base) (i := 8) (n := 2)
        (show q3.regs.get? .x12 = some (BitVec.ofNat 64 b.streamOffset) by id_regs) (by decide))
      have right := read10 (read_staged (b := base) (i := 8) (n := 2)
        (show q3.regs.get? .x10 = some (b.state) by id_regs) (by decide))
      simp only [base] at left right
      simp only [scalar, execute_RTYPE, run_bind, left, right, run_pure, RETIRE_SUCCESS]
      congr 1
      rw [BitVec.add_comm]
      rfl
  let q5 := update base q4 10 2 .x15 (enabled s.input.server)
  have f5 : ResidentFrame s.footprint s.machine q5 := updateFrame f4 .x15 _ (by simp [ScratchRegister])
  have pc4 : q4.regs.get? .PC = some (address base 10) := by id_regs
  have lr4 : q4.regs.get? .x11 = some (b.conn) := by id_regs
  have read4 : mappedBytes (liveMapping s q4) (address b.conn roleOffset) 8 = enabled s.input.server := entry.layout.roleWord
  have w4 : Executes [readAt base 10 2 (address b.conn roleOffset)] q4 q5 := by
    apply loadStep entry f4 10 2 (by decide) (by decide) pc4 (r 11) (r 15) 16
      .x15 (by decide) (address b.conn roleOffset) (b.conn) (by rfl)
      (readFixed _ (by simp [key, publicKey, b])) rfl
      (read11 lr4) (read11 (read_staged lr4 (by decide))) (enabled s.input.server)
    rw [read4]
    rfl
  let q6 := update base q5 12 2 .x5 ((1 : Word))
  have f6 : ResidentFrame s.footprint s.machine q6 := updateFrame f5 .x5 _ (by simp [ScratchRegister])
  have pc5 : q5.regs.get? .PC = some (address base 12) := by id_regs
  have w5 : Executes [plain base 12 2] q5 q6 := by
    apply step_value entry f5 12 2 (by decide) (by decide) pc5 (.ITYPE (1,r 0,r 5,.ADDI))
      rfl .x5 ((1 : Word)) (by decide)
    · exact observedPlain pc5 (fun _ => rfl)
    · simp only [scalar, execute_ITYPE, run_bind, run_pure, RETIRE_SUCCESS]
      rfl
  let q7 := update base q6 14 2 .x5 ((2048 : Word))
  have f7 : ResidentFrame s.footprint s.machine q7 := updateFrame f6 .x5 _ (by simp [ScratchRegister])
  have pc6 : q6.regs.get? .PC = some (address base 14) := by id_regs
  have w6 : Executes [plain base 14 2] q6 q7 := by
    apply step_value entry f6 14 2 (by decide) (by decide) pc6 (.SHIFTIOP (11,r 5,r 5,.SLLI))
      rfl .x5 ((2048 : Word)) (by decide)
    · exact observedPlain pc6 (fun _ => rfl)
    · have src := read5 (read_staged (b := base) (i := 14) (n := 2)
        (show q6.regs.get? .x5 = some 1 by id_regs) (by decide))
      simp only [base] at src
      simp only [scalar, execute_SHIFTIOP, run_bind, src, run_pure, RETIRE_SUCCESS]
      rfl
  let q8 := update base q7 16 2 .x11 (address b.conn 2048)
  have f8 : ResidentFrame s.footprint s.machine q8 := updateFrame f7 .x11 _ (by simp [ScratchRegister])
  have pc7 : q7.regs.get? .PC = some (address base 16) := by id_regs
  have w7 : Executes [plain base 16 2] q7 q8 := by
    apply step_value entry f7 16 2 (by decide) (by decide) pc7 (.RTYPE (r 5,r 11,r 11,.ADD))
      rfl .x11 (address b.conn 2048) (by decide)
    · exact observedPlain pc7 (fun _ => rfl)
    · have left := read11 (read_staged (b := base) (i := 16) (n := 2)
        (show q7.regs.get? .x11 = some (b.conn) by id_regs) (by decide))
      have right := read5 (read_staged (b := base) (i := 16) (n := 2)
        (show q7.regs.get? .x5 = some ((2048 : Word)) by id_regs) (by decide))
      simp only [base] at left right
      simp only [scalar, execute_RTYPE, run_bind, left, right, run_pure, RETIRE_SUCCESS]
      rfl
  let q9 := update base q8 18 2 .x13 (BitVec.ofNat 64 s.input.opened)
  have f9 : ResidentFrame s.footprint s.machine q9 := updateFrame f8 .x13 _ (by simp [ScratchRegister])
  have pc8 : q8.regs.get? .PC = some (address base 18) := by id_regs
  have lr8 : q8.regs.get? .x11 = some (address b.conn 2048) := by id_regs
  have read8 : mappedBytes (liveMapping s q8) (b.openedWord) 8 = BitVec.ofNat 64 s.input.opened := entry.layout.countWord
  have w8 : Executes [readAt base 18 2 (b.openedWord)] q8 q9 := by
    apply loadStep entry f8 18 2 (by decide) (by decide) pc8 (r 11) (r 13) 104
      .x13 (by decide) (b.openedWord) (address b.conn 2048) (by exact address_add b.conn 2048 104)
      (readFixed _ (by simp [key, publicKey, b])) rfl
      (read11 lr8) (read11 (read_staged lr8 (by decide))) (BitVec.ofNat 64 s.input.opened)
    rw [read8]
    rfl
  let q10 := update base q9 20 2 .x14 (BitVec.ofNat 64 s.input.peerLimit.val)
  have f10 : ResidentFrame s.footprint s.machine q10 := updateFrame f9 .x14 _ (by simp [ScratchRegister])
  have pc9 : q9.regs.get? .PC = some (address base 20) := by id_regs
  have lr9 : q9.regs.get? .x11 = some (address b.conn 2048) := by id_regs
  have read9 : mappedBytes (liveMapping s q9) (address b.conn peerLimitOffset) 8 = BitVec.ofNat 64 s.input.peerLimit.val := entry.layout.peerLimitWord
  have w9 : Executes [readAt base 20 2 (address b.conn peerLimitOffset)] q9 q10 := by
    apply loadStep entry f9 20 2 (by decide) (by decide) pc9 (r 11) (r 14) 32
      .x14 (by decide) (address b.conn peerLimitOffset) (address b.conn 2048) (by exact address_add b.conn 2048 32)
      (readFixed _ (by simp [key, publicKey, b])) rfl
      (read11 lr9) (read11 (read_staged lr9 (by decide))) (BitVec.ofNat 64 s.input.peerLimit.val)
    rw [read9]
    rfl
  let q11 := update base q10 22 4 .x17 ((352 : Word))
  have f11 : ResidentFrame s.footprint s.machine q11 := updateFrame f10 .x17 _ (by simp [ScratchRegister])
  have pc10 : q10.regs.get? .PC = some (address base 22) := by id_regs
  have w10 : Executes [plain base 22 4] q10 q11 := by
    apply step_value entry f10 22 4 (by decide) (by decide) pc10 (.ITYPE (352,r 0,r 17,.ADDI))
      rfl .x17 ((352 : Word)) (by decide)
    · exact observedPlain pc10 (fun _ => rfl)
    · simp only [scalar, execute_ITYPE, run_bind, run_pure, RETIRE_SUCCESS]
      rfl
  let q12 := update base q11 26 2 .x7 (noID)
  have f12 : ResidentFrame s.footprint s.machine q12 := updateFrame f11 .x7 _ (by simp [ScratchRegister])
  have pc11 : q11.regs.get? .PC = some (address base 26) := by id_regs
  have w11 : Executes [plain base 26 2] q11 q12 := by
    apply step_value entry f11 26 2 (by decide) (by decide) pc11 (.ITYPE (-1,r 0,r 7,.ADDI))
      rfl .x7 (noID) (by decide)
    · exact observedPlain pc11 (fun _ => rfl)
    · simp only [scalar, execute_ITYPE, run_bind, run_pure, RETIRE_SUCCESS]
      rfl
  refine ⟨q12, (append w0 (append w1 (append w2 (append w3 (append w4 (append w5 (append w6 (append w7 (append w8 (append w9 (append w10 w11))))))))))), by id_regs, f12, rfl, ?_⟩
  constructor <;> id_regs

end Quic.AssignIDs.RISCV64
