import Proofs.QuicAppPendingRISCV64Baseline

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Expected.AppPending.RISCV64 (observed)
open Quic.AppPending.Baseline (datum)

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/-- Readiness and equality of registers live at a linked byte offset. -/
def liveRegisters : Nat → List Register
  | 0 => [.x1, .x10, .x11, .x12, .x13]
  | 2 => [.x1, .x10, .x11, .x12, .x13]
  | 4 => [.x1, .x10, .x11, .x12, .x13]
  | 6 => [.x1, .x10, .x11, .x12, .x13]
  | 8 => [.x1, .x10, .x11, .x12, .x13]
  | 12 => [.x1, .x5, .x10, .x11, .x12, .x13]
  | 14 => [.x1, .x5, .x6, .x10, .x11, .x12, .x13]
  | 18 => [.x1, .x10, .x11, .x12, .x13]
  | 22 => [.x1, .x5, .x10, .x11, .x12, .x13]
  | 26 => [.x1, .x5, .x10, .x11, .x12, .x13]
  | 28 => [.x1, .x5, .x6, .x10, .x11, .x12, .x13]
  | 32 => [.x1, .x10, .x11, .x12, .x13]
  | 36 => [.x1, .x5, .x10, .x11, .x12, .x13]
  | 38 => [.x1, .x5, .x6, .x10, .x11, .x12, .x13]
  | 42 => [.x1, .x5, .x6, .x10, .x11, .x12, .x13]
  | 46 => [.x1, .x5, .x10, .x11, .x12, .x13]
  | 50 => [.x1, .x10, .x11, .x12, .x13]
  | 54 => [.x1, .x5, .x10, .x11, .x12, .x13]
  | 56 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14]
  | 60 => [.x1, .x10, .x11, .x12, .x13, .x14]
  | 64 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14]
  | 66 => [.x1, .x10, .x11, .x12, .x13, .x14]
  | 70 => [.x1, .x10, .x11, .x12, .x13, .x14, .x31]
  | 74 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14]
  | 78 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15]
  | 82 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15]
  | 86 => [.x1, .x6, .x10, .x11, .x12, .x13, .x14, .x15]
  | 88 => [.x1, .x6, .x10, .x11, .x12, .x13, .x14, .x15]
  | 92 => [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15]
  | 96 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 100 => [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15]
  | 104 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 108 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 112 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 114 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 116 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 120 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 124 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 128 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 132 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 136 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 140 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 144 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 148 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 152 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 156 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 160 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]
  | 164 => [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]
  | 168 => [.x1, .x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 172 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]
  | 176 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15]
  | 180 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x31]
  | 184 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 188 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31]
  | 192 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]
  | 196 => [.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x15]
  | 198 => [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 202 => [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 206 => [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 208 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 210 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 214 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 218 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 222 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 226 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 230 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 234 => [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 238 => [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]
  | 242 => [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 246 => [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x14, .x15]
  | 248 => [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
  | 252 => [.x1, .x13]
  | 254 => [.x1, .x5, .x13]
  | 258 => [.x1]
  | 260 => [.x1]
  | 262 => [.x1, .x13]
  | 266 => [.x1]
  | 268 => [.x1]
  | _ => []

def SameLive (off : Nat) (s t : RAMMachine) : Prop :=
  ∀ reg ∈ liveRegisters off, ∃ value : RegisterType reg,
    s.regs.get? reg = some value ∧ t.regs.get? reg = some value

structure PairRead (ml mr : ReadPolicy) : Prop where
  word : ∀ addr, ml (addr, 8) → mappedBytes ml.mapping addr 8 = mappedBytes mr.mapping addr 8
  byte : ∀ addr, ml (addr, 1) → mappedBytes ml.mapping addr 1 = mappedBytes mr.mapping addr 1

def PairLocation (base stop : Address) (s t : RAMMachine) : Prop :=
  (s.regs.get? .PC = some stop ∧ t.regs.get? .PC = some stop) ∨
    ∃ next, next ∈ sites ∧ s.regs.get? .PC = some (address base next) ∧
      t.regs.get? .PC = some (address base next) ∧ SameLive next s t

private theorem LocalRetirement.commit {base : Address} {off : Nat} {s t expected : RAMMachine}
    (step : LocalRetirement base off s t)
    (effect : (executeSite (instructionAt off)).run (staged base s off) =
      .ok (.Retire_Success ()) expected)
    {next : Address} (pc : expected.regs.get? .nextPC = some next) :
    t = put expected .PC next := by
  obtain ⟨after, next', ran, target, committed⟩ := step.executed
  rw [effect] at ran
  cases ran
  rw [pc] at target
  cases target
  exact committed

private theorem liveDistinct {off : Nat} (site : off ∈ sites) {reg : Register}
    (live : reg ∈ liveRegisters off) : reg ≠ .PC ∧ reg ≠ .nextPC := by
  have all : sites.all (fun i => decide (.PC ∉ liveRegisters i ∧ .nextPC ∉ liveRegisters i)) = true := by
    decide +kernel
  obtain ⟨pc, next⟩ := of_decide_eq_true (List.all_eq_true.mp all off site)
  exact ⟨fun h => pc (h ▸ live), fun h => next (h ▸ live)⟩

private theorem keepLinear {base : Address} {off next : Nat} {s t : RAMMachine}
    {dest : Register} {value : RegisterType dest}
    (live : SameLive off s t) (nextSite : next ∈ sites)
    (needs : ∀ reg ∈ liveRegisters next, reg = dest ∨ reg ∈ liveRegisters off) :
    SameLive next (linearWrite base s off dest value) (linearWrite base t off dest value) := by
  intro reg needed
  obtain ⟨differentPC, differentNext⟩ := liveDistinct nextSite needed
  by_cases eq : reg = dest
  · subst reg
    exact ⟨value, linearWrite_value _ _ _ _ _ differentPC, linearWrite_value _ _ _ _ _ differentPC⟩
  · have old := (needs reg needed).resolve_left eq
    obtain ⟨v, left, right⟩ := live reg old
    exact ⟨v, (linearWrite_reg _ _ _ _ _ _ differentPC differentNext eq).trans left,
      (linearWrite_reg _ _ _ _ _ _ differentPC differentNext eq).trans right⟩

private theorem commitLinear {base : Address} {off : Nat} {s t : RAMMachine}
    {dest : Register} {value : RegisterType dest}
    (step : LocalRetirement base off s t) (diff : Register.nextPC ≠ dest)
    (effect : (executeSite (instructionAt off)).run (staged base s off) =
      .ok (.Retire_Success ()) (put (staged base s off) dest value)) :
    t = linearWrite base s off dest value := by
  apply step.commit effect
  rw [read_put_other _ _ _ _ diff]
  exact read_put _ _ _

private theorem pairLinear {base stop : Address} {off next : Nat} {s t u v : RAMMachine}
    {dest : Register} {value : RegisterType dest}
    (left : LocalRetirement base off s u) (right : LocalRetirement base off t v)
    (live : SameLive off s t) (nextSite : next ∈ sites)
    (edge : off + instructionWidth off = next) (diff : Register.nextPC ≠ dest)
    (needs : ∀ reg ∈ liveRegisters next, reg = dest ∨ reg ∈ liveRegisters off)
    (effectL : (executeSite (instructionAt off)).run (staged base s off) =
      .ok (.Retire_Success ()) (put (staged base s off) dest value))
    (effectR : (executeSite (instructionAt off)).run (staged base t off) =
      .ok (.Retire_Success ()) (put (staged base t off) dest value)) :
    PairLocation base stop u v := by
  rw [commitLinear left diff effectL, commitLinear right diff effectR]
  exact .inr ⟨_, nextSite, edge ▸ linear_pc _ _ _, edge ▸ linear_pc _ _ _,
    keepLinear live nextSite needs⟩

private theorem keepRouted {base : Address} {off target next : Nat} {s t : RAMMachine}
    {taken : Bool} (live : SameLive off s t) (nextSite : next ∈ sites)
    (needs : ∀ reg ∈ liveRegisters next, reg ∈ liveRegisters off) :
    SameLive next (routed base s off target taken) (routed base t off target taken) := by
  intro reg needed
  obtain ⟨differentPC, differentNext⟩ := liveDistinct nextSite needed
  obtain ⟨v, left, right⟩ := live reg (needs reg needed)
  exact ⟨v, (routed_reg _ _ _ _ _ _ differentPC differentNext).trans left,
    (routed_reg _ _ _ _ _ _ differentPC differentNext).trans right⟩

private theorem pairRouted {base stop : Address} {off target next : Nat} {s t u v : RAMMachine}
    {taken : Bool} (live : SameLive off s t) (nextSite : next ∈ sites)
    (edge : (if taken then target else off + instructionWidth off) = next)
    (needs : ∀ reg ∈ liveRegisters next, reg ∈ liveRegisters off)
    (left : u = routed base s off target taken) (right : v = routed base t off target taken) :
    PairLocation base stop u v := by
  rw [left, right]
  exact .inr ⟨_, nextSite, edge ▸ routed_pc _ _ _ _ _, edge ▸ routed_pc _ _ _ _ _,
    keepRouted live nextSite needs⟩

private theorem loadObservation {base : Address} {off : Nat} {s t : RAMMachine}
    {imm : BitVec 12} {src dst : regidx} {unsigned : Bool} {width : Nat} {x : Address}
    (inst : expand (instructionAt off) = .LOAD (imm, src, dst, unsigned, width))
    (left : (rX_bits src).run s = .ok x s) (right : (rX_bits src).run t = .ok x t) :
    observed base off s = observed base off t := by
  simp only [observed, inst, Quic.Expected.AppPending.RISCV64.source, left, right]

private theorem readLocation {base : Address} {off : Nat} {s : RAMMachine}
    {imm : BitVec 12} {src dst : regidx} {unsigned : Bool} {width : Nat} {x : Address}
    (inst : expand (instructionAt off) = .LOAD (imm, src, dst, unsigned, width))
    (source : (rX_bits src).run s = .ok x s) :
    (observed base off s).read = some (x + sign_extend (m := 64) imm, width) := by
  simp only [observed, inst, Quic.Expected.AppPending.RISCV64.source, source, Int.toNat_natCast]

private theorem pairWord {ml mr : ReadPolicy} {base stop : Address}
    {off next : Nat} {s t u v : RAMMachine} {imm : BitVec 12} {src dst : regidx}
    {x : Address} {dest : Register}
    (left : LocalRetirement base off s u) (right : LocalRetirement base off t v)
    (readL : ReadAt ml base off s) (readR : ReadAt mr base off t) (borrow : PairRead ml mr)
    (live : SameLive off s t) (nextSite : next ∈ sites)
    (edge : off + instructionWidth off = next) (diff : Register.nextPC ≠ dest)
    (needs : ∀ reg ∈ liveRegisters next, reg = dest ∨ reg ∈ liveRegisters off)
    (inst : expand (instructionAt off) = .LOAD (imm, src, dst, false, 8))
    (sourceL : (rX_bits src).run s = .ok x s) (sourceR : (rX_bits src).run t = .ok x t)
    (stageL : (rX_bits src).run (staged base s off) = .ok x (staged base s off))
    (stageR : (rX_bits src).run (staged base t off) = .ok x (staged base t off))
    (value : Address → RegisterType dest)
    (putValue : ∀ m w, (wX_bits dst w).run m = .ok () (put m dest (value w))) :
    observed base off s = observed base off t ∧ PairLocation base stop u v := by
  let addr := x + sign_extend (m := 64) imm
  have grantL : ReadGrant ml ml.mapping (staged base s off) addr 8 :=
    readL.live _ (readLocation inst sourceL)
  have grantR : ReadGrant mr mr.mapping (staged base t off) addr 8 :=
    readR.live _ (readLocation inst sourceR)
  have data := borrow.word addr grantL.allowed
  refine ⟨loadObservation inst sourceL sourceR, pairLinear (value := value (mappedBytes ml.mapping addr 8)) left right live nextSite edge diff needs ?_ ?_⟩
  · unfold executeSite
    rw [inst]
    exact load_word_effect stageL grantL (putValue _ _)
  · unfold executeSite
    rw [inst]
    have performed := load_word_effect stageR grantR (putValue _ _)
    rw [← data] at performed
    exact performed

private theorem pairByte {ml mr : ReadPolicy} {base stop : Address}
    {off next : Nat} {s t u v : RAMMachine} {imm : BitVec 12} {src dst : regidx}
    {x : Address} {dest : Register}
    (left : LocalRetirement base off s u) (right : LocalRetirement base off t v)
    (readL : ReadAt ml base off s) (readR : ReadAt mr base off t) (borrow : PairRead ml mr)
    (live : SameLive off s t) (nextSite : next ∈ sites)
    (edge : off + instructionWidth off = next) (diff : Register.nextPC ≠ dest)
    (needs : ∀ reg ∈ liveRegisters next, reg = dest ∨ reg ∈ liveRegisters off)
    (inst : expand (instructionAt off) = .LOAD (imm, src, dst, true, 1))
    (sourceL : (rX_bits src).run s = .ok x s) (sourceR : (rX_bits src).run t = .ok x t)
    (stageL : (rX_bits src).run (staged base s off) = .ok x (staged base s off))
    (stageR : (rX_bits src).run (staged base t off) = .ok x (staged base t off))
    (value : Address → RegisterType dest)
    (putValue : ∀ m w, (wX_bits dst w).run m = .ok () (put m dest (value w))) :
    observed base off s = observed base off t ∧ PairLocation base stop u v := by
  let addr := x + sign_extend (m := 64) imm
  have grantL : ReadGrant ml ml.mapping (staged base s off) addr 1 :=
    readL.live _ (readLocation inst sourceL)
  have grantR : ReadGrant mr mr.mapping (staged base t off) addr 1 :=
    readR.live _ (readLocation inst sourceR)
  have data := borrow.byte addr grantL.allowed
  refine ⟨loadObservation inst sourceL sourceR, pairLinear (value := value ((mappedBytes ml.mapping addr 1).zeroExtend 64)) left right live nextSite edge diff needs ?_ ?_⟩
  · unfold executeSite
    rw [inst]
    exact load_byte_effect stageL grantL (putValue _ _)
  · unfold executeSite
    rw [inst]
    have performed := load_byte_effect stageR grantR (putValue _ _)
    rw [← data] at performed
    exact performed

private theorem commitBranch {base : Address} {off target : Nat} {s t : RAMMachine}
    {imm : BitVec 13} {ra rb : regidx} {x y : Address} {op : bop}
    (localStep : LocalRetirement base off s t) (pc : s.regs.get? .PC = some (address base off))
    (inst : expand (instructionAt off) = .BTYPE (imm, rb, ra, op))
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target)
    (left : (rX_bits ra).run (staged base s off) = .ok x (staged base s off))
    (right : (rX_bits rb).run (staged base s off) = .ok y (staged base s off)) :
    t = routed base s off target (branchCond x y op) := by
  have ready := localStep.flow
  simp only [FlowReady, inst] at ready
  have targetAddr : address base off + sign_extend (m := 64) imm = address base target := by
    simp only [address, BitVec.add_assoc, delta]
  have stagedPC : (staged base s off).regs.get? .PC = some (address base off) := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)]
  have calculated := branch_effect (staged base s off) (address base off) imm ra rb x y stagedPC
    left right ready.2 ready.1 op supported
  have eq : (executeSite (instructionAt off)).run (staged base s off) =
      .ok (.Retire_Success ()) (if branchCond x y op then
        put (staged base s off) .nextPC (address base target) else staged base s off) := by
    unfold executeSite
    rw [inst]
    simpa only [targetAddr] using calculated
  cases test : branchCond x y op
  · simp only [test, Bool.false_eq_true, if_false] at eq
    simp only [routed, Bool.false_eq_true, if_false]
    apply localStep.commit eq
    exact read_put _ _ _
  · simp only [test, if_true] at eq
    simp only [routed, if_true]
    apply localStep.commit eq
    exact read_put _ _ _

private theorem pairBranch {base stop : Address} {off target fall : Nat}
    {s t u v : RAMMachine} {imm : BitVec 13} {ra rb : regidx} {x y : Address} {op : bop}
    (left : LocalRetirement base off s u) (right : LocalRetirement base off t v)
    (pcL : s.regs.get? .PC = some (address base off)) (pcR : t.regs.get? .PC = some (address base off))
    (live : SameLive off s t)
    (inst : expand (instructionAt off) = .BTYPE (imm, rb, ra, op))
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target)
    (edge : off + instructionWidth off = fall)
    (targetSite : target ∈ sites) (fallSite : fall ∈ sites)
    (targetNeeds : ∀ reg ∈ liveRegisters target, reg ∈ liveRegisters off)
    (fallNeeds : ∀ reg ∈ liveRegisters fall, reg ∈ liveRegisters off)
    (firstL : (rX_bits ra).run (staged base s off) = .ok x (staged base s off))
    (firstR : (rX_bits ra).run (staged base t off) = .ok x (staged base t off))
    (secondL : (rX_bits rb).run (staged base s off) = .ok y (staged base s off))
    (secondR : (rX_bits rb).run (staged base t off) = .ok y (staged base t off)) :
    observed base off s = observed base off t ∧ PairLocation base stop u v := by
  refine ⟨by simp only [observed, inst], ?_⟩
  have movedL := commitBranch left pcL inst supported delta firstL secondL
  have movedR := commitBranch right pcR inst supported delta firstR secondR
  cases test : branchCond x y op
  · rw [test] at movedL movedR
    exact pairRouted live fallSite (by simpa using edge) fallNeeds movedL movedR
  · rw [test] at movedL movedR
    exact pairRouted live targetSite rfl targetNeeds movedL movedR

private theorem commitJump {base : Address} {off target : Nat} {s t : RAMMachine}
    {imm : BitVec 21} (localStep : LocalRetirement base off s t)
    (pc : s.regs.get? .PC = some (address base off))
    (inst : expand (instructionAt off) = .JAL (imm, r 0))
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target) :
    t = routed base s off target true := by
  let q := staged base s off
  let next := address base off + (if isRVC (half off) then 2 else 4)
  have stagedPC : q.regs.get? .PC = some (address base off) := by
    unfold q staged
    rwa [read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)]
  have stagedNext : q.regs.get? .nextPC = some next := read_put _ _ _
  have ready := localStep.flow
  simp only [FlowReady, inst] at ready
  have targetAddr : address base off + sign_extend (m := 64) imm = address base target := by
    simp only [address, BitVec.add_assoc, delta]
  have permitted := permit_jump q _ ready.2 ready.1
  have noWrite (m : RAMMachine) : (wX_bits (r 0) next).run m = .ok () m := rfl
  have effect : (executeSite (instructionAt off)).run q =
      .ok (.Retire_Success ()) (put q .nextPC (address base target)) := by
    unfold executeSite
    rw [inst, ← targetAddr]
    simp only [execute_JAL, run_bind, run_pure, run_read _ .PC _ stagedPC,
      show (get_next_pc ()).run q = .ok next q from run_read _ .nextPC _ stagedNext, permitted, noWrite]
  apply localStep.commit effect
  exact read_put _ _ _

private theorem pairJump {base stop : Address} {off target : Nat} {s t u v : RAMMachine}
    {imm : BitVec 21} (left : LocalRetirement base off s u) (right : LocalRetirement base off t v)
    (pcL : s.regs.get? .PC = some (address base off)) (pcR : t.regs.get? .PC = some (address base off))
    (live : SameLive off s t) (inst : expand (instructionAt off) = .JAL (imm, r 0))
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target)
    (targetSite : target ∈ sites) (targetNeeds : ∀ reg ∈ liveRegisters target, reg ∈ liveRegisters off) :
    observed base off s = observed base off t ∧ PairLocation base stop u v :=
  ⟨by simp only [observed, inst],
    pairRouted live targetSite rfl targetNeeds (commitJump left pcL inst delta) (commitJump right pcR inst delta)⟩

private theorem pairStore {base stop : Address} {off next : Nat} {s t u v : RAMMachine}
    {src : regidx} {x : Address}
    (left : LocalRetirement base off s u) (right : LocalRetirement base off t v)
    (live : SameLive off s t) (nextSite : next ∈ sites) (edge : off + 4 = next)
    (linkNeeded : ∀ reg ∈ liveRegisters next, reg = .x1) (linkLive : .x1 ∈ liveRegisters off)
    (inst : expand (instructionAt off) = .STORE (0, src, r 13, 8))
    (sourceL : (rX_bits (r 13)).run s = .ok x s) (sourceR : (rX_bits (r 13)).run t = .ok x t) :
    observed base off s = observed base off t ∧ PairLocation base stop u v := by
  have changedL := left.flow
  have changedR := right.flow
  simp only [FlowReady, inst] at changedL changedR
  have computed : address base off + 4 = address base next := by
    simp only [address, BitVec.add_assoc, ← edge, BitVec.ofNat_add]
    rfl
  refine ⟨by simp only [observed, inst, Quic.Expected.AppPending.RISCV64.source, sourceL, sourceR],
    .inr ⟨next, nextSite, computed ▸ changedL.1, computed ▸ changedR.1, ?_⟩⟩
  intro reg member
  have eq := linkNeeded reg member
  subst reg
  obtain ⟨link, linkL, linkR⟩ := live .x1 linkLive
  exact ⟨link, changedL.2.trans linkL, changedR.2.trans linkR⟩

private theorem pairReturn {base stop : Address} {off : Nat} {s t u v : RAMMachine}
    (left : LocalRetirement base off s u) (right : LocalRetirement base off t v)
    (linkL : s.regs.get? .x1 = some stop) (linkR : t.regs.get? .x1 = some stop)
    (inst : expand (instructionAt off) = .JALR (0, r 1, r 0)) :
    observed base off s = observed base off t ∧ PairLocation base stop u v := by
  have changedL := left.flow
  have changedR := right.flow
  simp only [FlowReady, inst] at changedL changedR
  exact ⟨by simp only [observed, inst], .inl ⟨changedL.trans linkL, changedR.trans linkR⟩⟩

def SiteCheck (off : Nat) : Prop :=
  ∀ (ml mr : ReadPolicy) (base stop : Address) (s t u v : RAMMachine),
    s.regs.get? .PC = some (address base off) → t.regs.get? .PC = some (address base off) →
    s.regs.get? .x1 = some stop → t.regs.get? .x1 = some stop →
    SameLive off s t → PairRead ml mr →
    ReadAt ml base off s → ReadAt mr base off t →
    LocalRetirement base off s u → LocalRetirement base off t v →
    observed base off s = observed base off t ∧ PairLocation base stop u v

set_option hygiene false in
local macro "site_pair" : tactic => `(tactic| (
  intro ml mr base stop s t u v pcL pcR linkL linkR live borrow readL readR resultL resultR))

set_option hygiene false in
local macro "pair_operand" off:num a:ident reg:term "number" idx:num l:ident r':ident sl:ident sr:ident : tactic =>
  `(tactic| (
    obtain ⟨$a, regL, regR⟩ := live $reg (by decide)
    have $l : (rX_bits (r $idx)).run s = .ok $a s := by
      simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ regL]
    have $r' : (rX_bits (r $idx)).run t = .ok $a t := by
      simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ regR]
    have $sl : (rX_bits (r $idx)).run (staged base s $off) = .ok $a (staged base s $off) := by
      have atStage : (staged base s $off).regs.get? $reg = some $a := by
        simpa only [staged, read_put_other _ _ _ _ (by decide : $reg ≠ .nextPC)] using regL
      simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atStage]
    have $sr : (rX_bits (r $idx)).run (staged base t $off) = .ok $a (staged base t $off) := by
      have atStage : (staged base t $off).regs.get? $reg = some $a := by
        simpa only [staged, read_put_other _ _ _ _ (by decide : $reg ≠ .nextPC)] using regR
      simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ atStage]))

set_option hygiene false in
local macro "pair_location" next:num dest:term "value" value:term : tactic => `(tactic| (
  refine ⟨rfl, pairLinear (next := $next) (dest := $dest) (value := $value)
    resultL resultR live (by decide) (by decide) (by decide) ?_ ?_ ?_⟩
  · intro g seen
    simp only [liveRegisters, List.mem_cons, List.not_mem_nil, or_false] at seen ⊢
    grind only))

set_option hygiene false in
local macro "pair_word" next:num dest:term : tactic => `(tactic| (
  refine pairWord (next := $next) (dest := $dest) resultL resultR readL readR borrow live
    (by decide) (by decide) (by decide) ?_ rfl lhsL lhsR stageL stageR id (by intros; rfl)
  intro g seen
  simp only [liveRegisters, List.mem_cons, List.not_mem_nil, or_false] at seen ⊢
  grind only))

set_option hygiene false in
local macro "pair_byte" next:num dest:term : tactic => `(tactic| (
  refine pairByte (next := $next) (dest := $dest) resultL resultR readL readR borrow live
    (by decide) (by decide) (by decide) ?_ rfl lhsL lhsR stageL stageR id (by intros; rfl)
  intro g seen
  simp only [liveRegisters, List.mem_cons, List.not_mem_nil, or_false] at seen ⊢
  grind only))

set_option hygiene false in
local macro "pair_branch" target:num fall:num : tactic => `(tactic| (
  refine pairBranch (target := $target) (fall := $fall) resultL resultR pcL pcR live
    rfl (by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) |
      exact .inr (.inr (.inr rfl))) (by decide) (by decide) (by decide) (by decide) ?_ ?_
    stageL stageR rhsStageL rhsStageR
  all_goals
    intro g seen
    simp only [liveRegisters, List.mem_cons, List.not_mem_nil, or_false] at seen ⊢
    grind only))

set_option hygiene false in
local macro "pair_jump" target:num : tactic => `(tactic| (
  refine pairJump (target := $target) resultL resultR pcL pcR live rfl (by decide) (by decide) ?_
  intro g seen
  simp only [liveRegisters, List.mem_cons, List.not_mem_nil, or_false] at seen ⊢
  grind only))
private theorem paired0 : SiteCheck 0 := by
  site_pair
  pair_operand 0 x .x11 number 11 lhsL lhsR stageL stageR
  pair_word 2 .x11

private theorem paired2 : SiteCheck 2 := by
  site_pair
  pair_operand 2 x .x11 number 11 lhsL lhsR stageL stageR
  pair_operand 2 y .x10 number 10 rhsL rhsR rhsStageL rhsStageR
  pair_location 4 .x11 value (x + y)
  · exact add_effect _ _ _ _ _ stageL rhsStageL rfl
  · exact add_effect _ _ _ _ _ stageR rhsStageR rfl

private theorem paired4 : SiteCheck 4 := by
  site_pair
  pair_operand 4 x .x12 number 12 lhsL lhsR stageL stageR
  pair_word 6 .x12

private theorem paired6 : SiteCheck 6 := by
  site_pair
  pair_operand 6 x .x12 number 12 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 6) = .ok 0 (staged base s 6) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 6) = .ok 0 (staged base t 6) := rfl
  pair_branch 32 8

private theorem paired8 : SiteCheck 8 := by
  site_pair
  pair_operand 8 x .x11 number 11 lhsL lhsR stageL stageR
  pair_word 12 .x5

private theorem paired12 : SiteCheck 12 := by
  site_pair
  pair_location 14 .x6 value (2 : Address)
  all_goals rfl

private theorem paired14 : SiteCheck 14 := by
  site_pair
  pair_operand 14 x .x5 number 5 lhsL lhsR stageL stageR
  pair_operand 14 y .x6 number 6 rhsL rhsR rhsStageL rhsStageR
  pair_branch 262 18

private theorem paired18 : SiteCheck 18 := by
  site_pair
  pair_operand 18 x .x11 number 11 lhsL lhsR stageL stageR
  pair_word 22 .x5

private theorem paired22 : SiteCheck 22 := by
  site_pair
  pair_operand 22 x .x5 number 5 lhsL lhsR stageL stageR
  pair_location 26 .x5 value (x &&& 6)
  · exact andi_effect 6 _ _ _ stageL rfl
  · exact andi_effect 6 _ _ _ stageR rfl

private theorem paired26 : SiteCheck 26 := by
  site_pair
  pair_location 28 .x6 value (2 : Address)
  all_goals rfl

private theorem paired28 : SiteCheck 28 := by
  site_pair
  pair_operand 28 x .x5 number 5 lhsL lhsR stageL stageR
  pair_operand 28 y .x6 number 6 rhsL rhsR rhsStageL rhsStageR
  pair_branch 262 32

private theorem paired32 : SiteCheck 32 := by
  site_pair
  pair_operand 32 x .x11 number 11 lhsL lhsR stageL stageR
  pair_word 36 .x5

private theorem paired36 : SiteCheck 36 := by
  site_pair
  pair_location 38 .x6 value (24576 : Address)
  all_goals rfl

private theorem paired38 : SiteCheck 38 := by
  site_pair
  pair_operand 38 x .x6 number 6 lhsL lhsR stageL stageR
  pair_location 42 .x6 value (x + 448)
  · exact addi_effect 448 _ _ _ stageL rfl
  · exact addi_effect 448 _ _ _ stageR rfl

private theorem paired42 : SiteCheck 42 := by
  site_pair
  pair_operand 42 x .x5 number 5 lhsL lhsR stageL stageR
  pair_operand 42 y .x6 number 6 rhsL rhsR rhsStageL rhsStageR
  pair_location 46 .x5 value (x &&& y)
  · exact and_effect _ _ _ _ _ stageL rhsStageL rfl
  · exact and_effect _ _ _ _ _ stageR rhsStageR rfl

private theorem paired46 : SiteCheck 46 := by
  site_pair
  pair_operand 46 x .x5 number 5 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 46) = .ok 0 (staged base s 46) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 46) = .ok 0 (staged base t 46) := rfl
  pair_branch 252 50

private theorem paired50 : SiteCheck 50 := by
  site_pair
  pair_operand 50 x .x11 number 11 lhsL lhsR stageL stageR
  pair_word 54 .x5

private theorem paired54 : SiteCheck 54 := by
  site_pair
  pair_location 56 .x14 value (-1 : Address)
  all_goals rfl

private theorem paired56 : SiteCheck 56 := by
  site_pair
  pair_operand 56 x .x5 number 5 lhsL lhsR stageL stageR
  pair_operand 56 y .x14 number 14 rhsL rhsR rhsStageL rhsStageR
  pair_branch 252 60

private theorem paired60 : SiteCheck 60 := by
  site_pair
  pair_operand 60 x .x10 number 10 lhsL lhsR stageL stageR
  pair_word 64 .x5

private theorem paired64 : SiteCheck 64 := by
  site_pair
  pair_operand 64 x .x10 number 10 lhsL lhsR stageL stageR
  pair_operand 64 y .x5 number 5 rhsL rhsR rhsStageL rhsStageR
  pair_location 66 .x10 value (x + y)
  · exact add_effect _ _ _ _ _ stageL rhsStageL rfl
  · exact add_effect _ _ _ _ _ stageR rhsStageR rfl

private theorem paired66 : SiteCheck 66 := by
  site_pair
  pair_operand 66 x .x11 number 11 lhsL lhsR stageL stageR
  pair_location 70 .x31 value (x + 2047)
  · exact addi_effect 2047 _ _ _ stageL rfl
  · exact addi_effect 2047 _ _ _ stageR rfl

private theorem paired70 : SiteCheck 70 := by
  site_pair
  pair_operand 70 x .x31 number 31 lhsL lhsR stageL stageR
  pair_word 74 .x5

private theorem paired74 : SiteCheck 74 := by
  site_pair
  have stageL : (rX_bits (r 0)).run (staged base s 74) = .ok 0 (staged base s 74) := rfl
  have stageR : (rX_bits (r 0)).run (staged base t 74) = .ok 0 (staged base t 74) := rfl
  pair_location 78 .x15 value (0 + 352)
  · exact addi_effect 352 _ _ _ stageL rfl
  · exact addi_effect 352 _ _ _ stageR rfl

private theorem paired78 : SiteCheck 78 := by
  site_pair
  pair_operand 78 x .x5 number 5 lhsL lhsR stageL stageR
  pair_operand 78 y .x14 number 14 rhsL rhsR rhsStageL rhsStageR
  pair_branch 262 82

private theorem paired82 : SiteCheck 82 := by
  site_pair
  pair_operand 82 x .x5 number 5 lhsL lhsR stageL stageR
  pair_operand 82 y .x15 number 15 rhsL rhsR rhsStageL rhsStageR
  pair_location 86 .x6 value (x * y)
  · exact multiplyLowEffect (r 5) (r 15) (r 6) x y stageL rhsStageL rfl
  · exact multiplyLowEffect (r 5) (r 15) (r 6) x y stageR rhsStageR rfl

private theorem paired86 : SiteCheck 86 := by
  site_pair
  pair_operand 86 x .x6 number 6 lhsL lhsR stageL stageR
  pair_operand 86 y .x10 number 10 rhsL rhsR rhsStageL rhsStageR
  pair_location 88 .x6 value (x + y)
  · exact add_effect _ _ _ _ _ stageL rhsStageL rfl
  · exact add_effect _ _ _ _ _ stageR rhsStageR rfl

private theorem paired88 : SiteCheck 88 := by
  site_pair
  pair_operand 88 x .x6 number 6 lhsL lhsR stageL stageR
  pair_word 92 .x5

private theorem paired92 : SiteCheck 92 := by
  site_pair
  pair_operand 92 x .x6 number 6 lhsL lhsR stageL stageR
  pair_word 96 .x7

private theorem paired96 : SiteCheck 96 := by
  site_pair
  pair_operand 96 x .x7 number 7 lhsL lhsR stageL stageR
  pair_operand 96 y .x14 number 14 rhsL rhsR rhsStageL rhsStageR
  pair_branch 78 100

private theorem paired100 : SiteCheck 100 := by
  site_pair
  pair_operand 100 x .x6 number 6 lhsL lhsR stageL stageR
  pair_word 104 .x7

private theorem paired104 : SiteCheck 104 := by
  site_pair
  pair_operand 104 x .x7 number 7 lhsL lhsR stageL stageR
  pair_location 108 .x16 value (x &&& 1536)
  · exact andi_effect 1536 _ _ _ stageL rfl
  · exact andi_effect 1536 _ _ _ stageR rfl

private theorem paired108 : SiteCheck 108 := by
  site_pair
  pair_operand 108 x .x16 number 16 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 108) = .ok 0 (staged base s 108) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 108) = .ok 0 (staged base t 108) := rfl
  pair_branch 252 112

private theorem paired112 : SiteCheck 112 := by
  site_pair
  pair_operand 112 x .x12 number 12 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 112) = .ok 0 (staged base s 112) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 112) = .ok 0 (staged base t 112) := rfl
  pair_branch 208 114

private theorem paired114 : SiteCheck 114 := by
  site_pair
  pair_location 116 .x16 value (4096 : Address)
  all_goals rfl

private theorem paired116 : SiteCheck 116 := by
  site_pair
  pair_operand 116 x .x7 number 7 lhsL lhsR stageL stageR
  pair_operand 116 y .x16 number 16 rhsL rhsR rhsStageL rhsStageR
  pair_location 120 .x16 value (x &&& y)
  · exact and_effect _ _ _ _ _ stageL rhsStageL rfl
  · exact and_effect _ _ _ _ _ stageR rhsStageR rfl

private theorem paired120 : SiteCheck 120 := by
  site_pair
  pair_operand 120 x .x16 number 16 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 120) = .ok 0 (staged base s 120) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 120) = .ok 0 (staged base t 120) := rfl
  pair_branch 132 124

private theorem paired124 : SiteCheck 124 := by
  site_pair
  pair_operand 124 x .x7 number 7 lhsL lhsR stageL stageR
  pair_location 128 .x16 value (x &&& 256)
  · exact andi_effect 256 _ _ _ stageL rfl
  · exact andi_effect 256 _ _ _ stageR rfl

private theorem paired128 : SiteCheck 128 := by
  site_pair
  pair_operand 128 x .x16 number 16 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 128) = .ok 0 (staged base s 128) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 128) = .ok 0 (staged base t 128) := rfl
  pair_branch 252 132

private theorem paired132 : SiteCheck 132 := by
  site_pair
  pair_operand 132 x .x7 number 7 lhsL lhsR stageL stageR
  pair_location 136 .x16 value (x >>> 11)
  · change (execute_SHIFTIOP 11 (r 7) (r 16) .SRLI).run (staged base s 132) = _
    simp only [execute_SHIFTIOP, run_bind, stageL, run_pure]
    rfl
  · change (execute_SHIFTIOP 11 (r 7) (r 16) .SRLI).run (staged base t 132) = _
    simp only [execute_SHIFTIOP, run_bind, stageR, run_pure]
    rfl

private theorem paired136 : SiteCheck 136 := by
  site_pair
  pair_operand 136 x .x16 number 16 lhsL lhsR stageL stageR
  pair_location 140 .x16 value (x &&& 1)
  · exact andi_effect 1 _ _ _ stageL rfl
  · exact andi_effect 1 _ _ _ stageR rfl

private theorem paired140 : SiteCheck 140 := by
  site_pair
  pair_operand 140 x .x16 number 16 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 140) = .ok 0 (staged base s 140) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 140) = .ok 0 (staged base t 140) := rfl
  pair_branch 78 144

private theorem paired144 : SiteCheck 144 := by
  site_pair
  pair_operand 144 x .x6 number 6 lhsL lhsR stageL stageR
  pair_byte 148 .x16

private theorem paired148 : SiteCheck 148 := by
  site_pair
  pair_operand 148 x .x16 number 16 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 148) = .ok 0 (staged base s 148) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 148) = .ok 0 (staged base t 148) := rfl
  pair_branch 252 152

private theorem paired152 : SiteCheck 152 := by
  site_pair
  pair_operand 152 x .x6 number 6 lhsL lhsR stageL stageR
  pair_word 156 .x16

private theorem paired156 : SiteCheck 156 := by
  site_pair
  pair_operand 156 x .x6 number 6 lhsL lhsR stageL stageR
  pair_word 160 .x17

private theorem paired160 : SiteCheck 160 := by
  site_pair
  pair_operand 160 x .x16 number 16 lhsL lhsR stageL stageR
  pair_operand 160 y .x17 number 17 rhsL rhsR rhsStageL rhsStageR
  pair_branch 198 164

private theorem paired164 : SiteCheck 164 := by
  site_pair
  pair_operand 164 x .x17 number 17 lhsL lhsR stageL stageR
  pair_operand 164 y .x16 number 16 rhsL rhsR rhsStageL rhsStageR
  pair_branch 78 168

private theorem paired168 : SiteCheck 168 := by
  site_pair
  pair_operand 168 x .x6 number 6 lhsL lhsR stageL stageR
  pair_word 172 .x17

private theorem paired172 : SiteCheck 172 := by
  site_pair
  pair_operand 172 x .x16 number 16 lhsL lhsR stageL stageR
  pair_operand 172 y .x17 number 17 rhsL rhsR rhsStageL rhsStageR
  pair_branch 78 176

private theorem paired176 : SiteCheck 176 := by
  site_pair
  pair_operand 176 x .x11 number 11 lhsL lhsR stageL stageR
  pair_location 180 .x31 value (x + 2047)
  · exact addi_effect 2047 _ _ _ stageL rfl
  · exact addi_effect 2047 _ _ _ stageR rfl

private theorem paired180 : SiteCheck 180 := by
  site_pair
  pair_operand 180 x .x31 number 31 lhsL lhsR stageL stageR
  pair_word 184 .x16

private theorem paired184 : SiteCheck 184 := by
  site_pair
  pair_operand 184 x .x11 number 11 lhsL lhsR stageL stageR
  pair_location 188 .x31 value (x + 2047)
  · exact addi_effect 2047 _ _ _ stageL rfl
  · exact addi_effect 2047 _ _ _ stageR rfl

private theorem paired188 : SiteCheck 188 := by
  site_pair
  pair_operand 188 x .x31 number 31 lhsL lhsR stageL stageR
  pair_word 192 .x17

private theorem paired192 : SiteCheck 192 := by
  site_pair
  pair_operand 192 x .x16 number 16 lhsL lhsR stageL stageR
  pair_operand 192 y .x17 number 17 rhsL rhsR rhsStageL rhsStageR
  pair_branch 252 196

private theorem paired196 : SiteCheck 196 := by
  site_pair
  pair_jump 78

private theorem paired198 : SiteCheck 198 := by
  site_pair
  pair_operand 198 x .x7 number 7 lhsL lhsR stageL stageR
  pair_location 202 .x16 value (x &&& 128)
  · exact andi_effect 128 _ _ _ stageL rfl
  · exact andi_effect 128 _ _ _ stageR rfl

private theorem paired202 : SiteCheck 202 := by
  site_pair
  pair_operand 202 x .x16 number 16 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 202) = .ok 0 (staged base s 202) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 202) = .ok 0 (staged base t 202) := rfl
  pair_branch 252 206

private theorem paired206 : SiteCheck 206 := by
  site_pair
  pair_jump 242

private theorem paired208 : SiteCheck 208 := by
  site_pair
  pair_location 210 .x16 value (4096 : Address)
  all_goals rfl

private theorem paired210 : SiteCheck 210 := by
  site_pair
  pair_operand 210 x .x16 number 16 lhsL lhsR stageL stageR
  pair_location 214 .x16 value (x + 128)
  · exact addi_effect 128 _ _ _ stageL rfl
  · exact addi_effect 128 _ _ _ stageR rfl

private theorem paired214 : SiteCheck 214 := by
  site_pair
  pair_operand 214 x .x7 number 7 lhsL lhsR stageL stageR
  pair_operand 214 y .x16 number 16 rhsL rhsR rhsStageL rhsStageR
  pair_location 218 .x16 value (x &&& y)
  · exact and_effect _ _ _ _ _ stageL rhsStageL rfl
  · exact and_effect _ _ _ _ _ stageR rhsStageR rfl

private theorem paired218 : SiteCheck 218 := by
  site_pair
  pair_operand 218 x .x16 number 16 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 218) = .ok 0 (staged base s 218) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 218) = .ok 0 (staged base t 218) := rfl
  pair_branch 252 222

private theorem paired222 : SiteCheck 222 := by
  site_pair
  pair_operand 222 x .x6 number 6 lhsL lhsR stageL stageR
  pair_byte 226 .x16

private theorem paired226 : SiteCheck 226 := by
  site_pair
  pair_operand 226 x .x16 number 16 lhsL lhsR stageL stageR
  have rhsStageL : (rX_bits (r 0)).run (staged base s 226) = .ok 0 (staged base s 226) := rfl
  have rhsStageR : (rX_bits (r 0)).run (staged base t 226) = .ok 0 (staged base t 226) := rfl
  pair_branch 252 230

private theorem paired230 : SiteCheck 230 := by
  site_pair
  pair_operand 230 x .x6 number 6 lhsL lhsR stageL stageR
  pair_word 234 .x16

private theorem paired234 : SiteCheck 234 := by
  site_pair
  pair_operand 234 x .x6 number 6 lhsL lhsR stageL stageR
  pair_word 238 .x17

private theorem paired238 : SiteCheck 238 := by
  site_pair
  pair_operand 238 x .x16 number 16 lhsL lhsR stageL stageR
  pair_operand 238 y .x17 number 17 rhsL rhsR rhsStageL rhsStageR
  pair_branch 252 242

private theorem paired242 : SiteCheck 242 := by
  site_pair
  pair_operand 242 x .x7 number 7 lhsL lhsR stageL stageR
  pair_location 246 .x7 value (x &&& 48)
  · exact andi_effect 48 _ _ _ stageL rfl
  · exact andi_effect 48 _ _ _ stageR rfl

private theorem paired246 : SiteCheck 246 := by
  site_pair
  pair_location 248 .x16 value (16 : Address)
  all_goals rfl

private theorem paired248 : SiteCheck 248 := by
  site_pair
  pair_operand 248 x .x7 number 7 lhsL lhsR stageL stageR
  pair_operand 248 y .x16 number 16 rhsL rhsR rhsStageL rhsStageR
  pair_branch 78 252

private theorem paired252 : SiteCheck 252 := by
  site_pair
  pair_location 254 .x5 value (1 : Address)
  all_goals rfl

private theorem paired254 : SiteCheck 254 := by
  site_pair
  pair_operand 254 x .x13 number 13 lhsL lhsR stageL stageR
  refine pairStore (next := 258) resultL resultR live (by decide) (by decide) ?_ (by decide)
    rfl lhsL lhsR
  intro g seen
  simpa only [liveRegisters, List.mem_singleton] using seen

private theorem paired258 : SiteCheck 258 := by
  site_pair
  pair_location 260 .x10 value (0 : Address)
  all_goals rfl

private theorem paired260 : SiteCheck 260 := by
  site_pair
  exact pairReturn resultL resultR linkL linkR rfl

private theorem paired262 : SiteCheck 262 := by
  site_pair
  pair_operand 262 x .x13 number 13 lhsL lhsR stageL stageR
  refine pairStore (next := 266) resultL resultR live (by decide) (by decide) ?_ (by decide)
    rfl lhsL lhsR
  intro g seen
  simpa only [liveRegisters, List.mem_singleton] using seen

private theorem paired266 : SiteCheck 266 := by
  site_pair
  pair_location 268 .x10 value (0 : Address)
  all_goals rfl

private theorem paired268 : SiteCheck 268 := by
  site_pair
  exact pairReturn resultL resultR linkL linkR rfl


theorem pairedSite {off : Nat} (site : off ∈ sites) : SiteCheck off := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
     | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paired0
  · exact paired2
  · exact paired4
  · exact paired6
  · exact paired8
  · exact paired12
  · exact paired14
  · exact paired18
  · exact paired22
  · exact paired26
  · exact paired28
  · exact paired32
  · exact paired36
  · exact paired38
  · exact paired42
  · exact paired46
  · exact paired50
  · exact paired54
  · exact paired56
  · exact paired60
  · exact paired64
  · exact paired66
  · exact paired70
  · exact paired74
  · exact paired78
  · exact paired82
  · exact paired86
  · exact paired88
  · exact paired92
  · exact paired96
  · exact paired100
  · exact paired104
  · exact paired108
  · exact paired112
  · exact paired114
  · exact paired116
  · exact paired120
  · exact paired124
  · exact paired128
  · exact paired132
  · exact paired136
  · exact paired140
  · exact paired144
  · exact paired148
  · exact paired152
  · exact paired156
  · exact paired160
  · exact paired164
  · exact paired168
  · exact paired172
  · exact paired176
  · exact paired180
  · exact paired184
  · exact paired188
  · exact paired192
  · exact paired196
  · exact paired198
  · exact paired202
  · exact paired206
  · exact paired208
  · exact paired210
  · exact paired214
  · exact paired218
  · exact paired222
  · exact paired226
  · exact paired230
  · exact paired234
  · exact paired238
  · exact paired242
  · exact paired246
  · exact paired248
  · exact paired252
  · exact paired254
  · exact paired258
  · exact paired260
  · exact paired262
  · exact paired266
  · exact paired268


end Quic.AppPending.RISCV64
