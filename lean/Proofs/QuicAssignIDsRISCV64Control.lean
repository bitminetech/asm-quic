import Proofs.RISCV64ResidentWord
import Proofs.QuicAssignIDsRISCV64Commit

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def locateTrace (base : Baseline.Address) (b : Layout) : List Access :=
  [readAt base 32 4 (address b.conn headOffset), plain base 36 2]

def exitTrace (base : Baseline.Address) : List Access := [plain base 84 2, plain base 86 2]

theorem guardWords {opened limit : Nat} (ho : opened ≤ limit) (hl : limit ≤ 2^60) :
    decide ((BitVec.ofNat 64 limit).toNat ≤ (BitVec.ofNat 64 opened).toNat) =
      decide (limit ≤ opened) := by
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show opened < 2^64 by omega), Nat.mod_eq_of_lt (show limit < 2^64 by omega)]

theorem guard {l : Load .linuxRV} {s : Guest} {m : RAMMachine} (e : Loaded l s)
    (fr : ResidentFrame s.footprint s.machine m) {opened : Nat}
    (pc : m.regs.get? .PC = some (address l.actualEntry 28))
    (regs : LoopRegs m s.layout s.input.server opened s.input.peerLimit.val)
    (bound : opened ≤ s.input.peerLimit.val) :
    Executes [plain l.actualEntry 28 4] m
      (jump l.actualEntry m (if s.input.peerLimit.val ≤ opened then 84 else 32)) := by
  have run := branchStep e fr 28 84 4 (by decide) (by decide) (by decide) pc 56
    (branchTarget _ _ _ _ (by decide)) .BGEU (by simp) (r 13) (r 14) _ _ rfl
    (read13 (read_staged regs.count (by decide))) (read14 (read_staged regs.peer (by decide)))
  simpa only [branchCond, guardWords bound e.wellFormed.valid.1, decide_eq_true_eq] using run

theorem selectResult {l : Load .linuxRV} {s : Guest} {m : RAMMachine} (e : Loaded l s)
    (fr : ResidentFrame s.footprint s.machine m)
    (pc : m.regs.get? .PC = some (address l.actualEntry 64))
    (v : Word) (selected : m.regs.get? .x10 = some v) :
    Executes [plain l.actualEntry 64 2] m (jump l.actualEntry m (if v = 0 then 84 else 66)) := by
  have run := branchStep e fr 64 84 2 (by decide) (by decide) (by decide) pc 20
    (branchTarget _ _ _ _ (by decide)) .BEQ (by simp) (r 10) (r 0) v 0 rfl
    (read10 (read_staged selected (by decide))) (read0 _)
  simpa [branchCond] using run

theorem locate {l : Load .linuxRV} {s : Guest} {m : RAMMachine} (e : Loaded l s)
    (fr : ResidentFrame s.footprint s.machine m) {opened : Nat}
    (pc : m.regs.get? .PC = some (address l.actualEntry 32))
    (regs : LoopRegs m s.layout s.input.server opened s.input.peerLimit.val)
    (head : Option Flag)
    (memory : liveWord s m (address s.layout.conn headOffset) = linkWord head) :
    let a := update l.actualEntry m 32 4 .x16 (linkWord head)
    let t := update l.actualEntry a 36 2 .x10 0
    Executes (locateTrace l.actualEntry s.layout) m t := by
  intro a t
  have first : Executes [readAt l.actualEntry 32 4 (address s.layout.conn headOffset)] m a := by
    apply loadStep e fr 32 4 (by decide) (by decide) pc (r 11) (r 16) 136
      .x16 (by decide) (address s.layout.conn headOffset) (address s.layout.conn 2048)
      (address_add _ 2048 136) (readFixed _ (by simp [key, publicKey])) rfl
      (read11 regs.biased) (read11 (read_staged regs.biased (by decide))) (linkWord head)
    change (wX_bits (r 16) (liveWord s m (address s.layout.conn headOffset))).run _ = _
    rw [memory]
    rfl
  have fa : ResidentFrame s.footprint s.machine a := updateFrame fr .x16 _ (by simp [ScratchRegister])
  have pa : a.regs.get? .PC = some (address l.actualEntry 36) := by id_regs
  have last : Executes [plain l.actualEntry 36 2] a t := by
    apply step_value e fa 36 2 (by decide) (by decide) pa _ rfl .x10 _ (by decide)
    · exact observedPlain pa (fun _ => rfl)
    · rfl
  exact append first last

theorem finish {l : Load .linuxRV} {s : Guest} {m : RAMMachine} (e : Loaded l s)
    (fr : ResidentFrame s.footprint s.machine m)
    (pc : m.regs.get? .PC = some (address l.actualEntry 84)) :
    ∃ t, Executes (exitTrace l.actualEntry) m t ∧ ResidentFrame s.footprint s.machine t ∧
      t.regs.get? .PC = some (returnPC l) ∧ t.regs.get? .x10 = some 0 ∧ t.mem = m.mem := by
  let a := update l.actualEntry m 84 2 .x10 0
  let q := staged l.actualEntry a 86 2
  let t := retired (put q .nextPC (returnPC l)) (returnPC l)
  have first : Executes [plain l.actualEntry 84 2] m a := by
    apply step_value e fr 84 2 (by decide) (by decide) pc _ rfl .x10 _ (by decide)
    · exact observedPlain pc (fun _ => rfl)
    · rfl
  have fa : ResidentFrame s.footprint s.machine a := updateFrame fr .x10 _ (by simp [ScratchRegister])
  have fq : ResidentFrame s.footprint s.machine q := afterStaging fa
  have last : Executes [plain l.actualEntry 86 2] a t := retStep e fa (by id_regs)
  refine ⟨t, append first last, ?_, by unfold t q; id_regs, by unfold t q; id_regs, rfl⟩
  exact resident_trans (resident_trans fq (resident_put _ _ _ _ (by simp [ScratchRegister])))
    (resident_put _ _ _ _ (by simp [ScratchRegister]))

end Quic.AssignIDs.RISCV64
