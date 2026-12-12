import Proofs.QuicLayoutX86Output

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private inductive Scalar where
  | reg (r : GPR)
  | imm (v : Address)
  deriving DecidableEq

private def Scalar.operand : Scalar → Operand
  | .reg r => .reg r
  | .imm v => .imm v

private def Scalar.read (s : Cpu) : Scalar → Address
  | .reg r => s.regs.get r
  | .imm v => v

private inductive Action where
  | compareMem (base : GPR) (offset : Nat) (right : Scalar)
  | compareReg (left : GPR) (right : Scalar)
  | test (left right : GPR)
  | branch (cond : Cc) (disp : Nat)
  | load (dst : GPR) (offset : Nat)
  | immediate (size : Size) (dst : GPR) (value : Address)
  | move (dst src : GPR)
  | store (offset : Nat) (value : Scalar)
  | mul (dst src : GPR) (constant : Address)
  | lea (dst base : GPR) (index : Option GPR) (offset : Address)
  | add (dst : GPR) (value : Address)
  | and (dst : GPR) (value : Address)
  | clear
  | ret
  deriving DecidableEq

private def Action.op : Action → Op
  | .compareMem base offset right =>
    .bin .cmp .q (.mem {base := some base, disp := BitVec.ofNat 64 offset}) right.operand
  | .compareReg left right => .bin .cmp .q (.reg left) right.operand
  | .test left right => .bin .test .q (.reg left) (.reg right)
  | .branch cond disp => .jcc cond (BitVec.ofNat 64 disp)
  | .load dst offset => .mov .q (.reg dst) (.mem {base := some .rdi, disp := BitVec.ofNat 64 offset})
  | .immediate size dst value => .mov size (.reg dst) (.imm value)
  | .move dst src => .mov .q (.reg dst) (.reg src)
  | .store offset value => .mov .q (.mem {base := some .rsi, disp := BitVec.ofNat 64 offset}) value.operand
  | .mul dst src constant => .imulr .q dst (.reg src) (some constant)
  | .lea dst base index offset => .lea .q dst {base := some base, index := index, disp := offset}
  | .add dst value => .bin .add .q (.reg dst) (.imm value)
  | .and dst value => .bin .and .q (.reg dst) (.imm value)
  | .clear => .bin .xor .d (.reg .rax) (.reg .rax)
  | .ret => .ret

private structure InstructionRow where
  off : Nat
  len : Nat
  action : Action
  deriving DecidableEq

private def InstructionRow.instruction (row : InstructionRow) : Instr := ⟨row.action.op, row.len⟩

private def instructionRows : List InstructionRow := [
  ⟨0, 5, .compareMem .rsi 8 (.imm 32)⟩,
  ⟨5, 6, .branch .b 345⟩,
  ⟨11, 7, .compareMem .rsi 0 (.imm 192)⟩,
  ⟨18, 6, .branch .b 338⟩,
  ⟨24, 3, .move .rsi .rdx⟩,
  ⟨27, 7, .compareMem .rdi 0 (.imm 192)⟩,
  ⟨34, 6, .branch .b 322⟩,
  ⟨40, 5, .compareMem .rdi 8 (.imm 1)⟩,
  ⟨45, 6, .branch .ne 311⟩,
  ⟨51, 4, .load .rax 16⟩,
  ⟨55, 4, .compareReg .rax (.imm 1)⟩,
  ⟨59, 2, .branch .e 10⟩,
  ⟨61, 4, .compareReg .rax (.imm 2)⟩,
  ⟨65, 6, .branch .ne 291⟩,
  ⟨71, 4, .load .r8 56⟩,
  ⟨75, 3, .test .r8 .r8⟩,
  ⟨78, 6, .branch .e 278⟩,
  ⟨84, 7, .compareReg .r8 (.imm 65536)⟩,
  ⟨91, 6, .branch .ae 265⟩,
  ⟨97, 4, .load .r9 64⟩,
  ⟨101, 3, .test .r9 .r9⟩,
  ⟨104, 6, .branch .e 252⟩,
  ⟨110, 7, .compareReg .r9 (.imm 1048576)⟩,
  ⟨117, 6, .branch .a 239⟩,
  ⟨123, 4, .load .r10 72⟩,
  ⟨127, 7, .compareReg .r10 (.imm 65536)⟩,
  ⟨134, 6, .branch .b 222⟩,
  ⟨140, 10, .immediate .q .r11 1099511627776⟩,
  ⟨150, 3, .compareReg .r10 (.reg .r11)⟩,
  ⟨153, 6, .branch .a 203⟩,
  ⟨159, 4, .lea .rax .r10 none (-1)⟩,
  ⟨163, 3, .test .rax .r10⟩,
  ⟨166, 6, .branch .ne 190⟩,
  ⟨172, 4, .compareMem .rdi 80 (.reg .r11)⟩,
  ⟨176, 6, .branch .ae 180⟩,
  ⟨182, 4, .load .rax 88⟩,
  ⟨186, 3, .test .rax .rax⟩,
  ⟨189, 6, .branch .e 167⟩,
  ⟨195, 3, .compareReg .rax (.reg .r11)⟩,
  ⟨198, 6, .branch .ae 158⟩,
  ⟨204, 4, .compareMem .rdi 96 (.reg .r11)⟩,
  ⟨208, 6, .branch .ae 148⟩,
  ⟨214, 10, .immediate .q .r11 1152921504606846976⟩,
  ⟨224, 4, .compareMem .rdi 104 (.reg .r11)⟩,
  ⟨228, 6, .branch .ae 128⟩,
  ⟨234, 4, .compareMem .rdi 112 (.reg .r11)⟩,
  ⟨238, 2, .branch .ae 122⟩,
  ⟨240, 4, .compareMem .rdi 120 (.reg .r11)⟩,
  ⟨244, 2, .branch .ae 116⟩,
  ⟨246, 8, .compareMem .rdi 128 (.imm 0)⟩,
  ⟨254, 2, .branch .e 106⟩,
  ⟨256, 8, .compareMem .rdi 136 (.imm 1)⟩,
  ⟨264, 2, .branch .a 96⟩,
  ⟨266, 11, .compareMem .rdi 184 (.imm 8388608)⟩,
  ⟨277, 2, .branch .ae 83⟩,
  ⟨279, 7, .load .rax 144⟩,
  ⟨286, 4, .compareReg .rax (.imm 16)⟩,
  ⟨290, 2, .branch .b 70⟩,
  ⟨292, 6, .compareReg .rax (.imm 65536)⟩,
  ⟨298, 2, .branch .a 62⟩,
  ⟨300, 7, .mul .rdx .r8 2520⟩,
  ⟨307, 7, .add .rdx 1480⟩,
  ⟨314, 7, .mul .rcx .r9 352⟩,
  ⟨321, 5, .lea .rcx .rcx (some .rdx) 63⟩,
  ⟨326, 4, .and .rcx (-64)⟩,
  ⟨330, 4, .lea .rax .rcx (some .r10) 0⟩,
  ⟨334, 3, .store 0 (.reg .rax)⟩,
  ⟨337, 8, .store 8 (.imm 1480)⟩,
  ⟨345, 4, .store 16 (.reg .rdx)⟩,
  ⟨349, 4, .store 24 (.reg .rcx)⟩,
  ⟨353, 2, .clear⟩,
  ⟨355, 1, .ret⟩,
  ⟨356, 5, .immediate .d .rax 1⟩,
  ⟨361, 1, .ret⟩,
  ⟨362, 5, .immediate .d .rax 6⟩,
  ⟨367, 1, .ret⟩
]

private theorem rowsDecoded :
    instructionRows.all (fun r => decide (decode (x86Image.drop r.off) = some r.instruction)) = true := by
  decide +kernel

private theorem rowDecode {r : InstructionRow} (listed : r ∈ instructionRows) :
    decode (x86Image.drop r.off) = some r.instruction :=
  of_decide_eq_true ((List.all_eq_true.mp rowsDecoded) r listed)

private def Scalar.source : Scalar → List GPR
  | .reg r => [r]
  | .imm _ => []

private def Action.sources : Action → List GPR
  | .compareMem base _ right => base :: right.source
  | .compareReg left right => left :: right.source
  | .test lhs rhs => [lhs, rhs]
  | .move _ src => [src]
  | .load _ _ => [.rdi]
  | .store _ _ => [.rsi]
  | _ => []

private def Action.destination : Action → Option GPR
  | .load dst _ | .immediate _ dst _ | .move dst _
  | .mul dst _ _ | .lea dst _ _ _ | .add dst _ | .and dst _ => some dst
  | .clear => some .rax
  | _ => none

private def Action.setsCondition : Action → Bool
  | .compareMem .. | .compareReg .. | .test .. => true
  | _ => false

private def Action.branching : Action → Bool
  | .branch .. => true
  | _ => false

private def InstructionRow.successors (r : InstructionRow) : List Nat :=
  match r.action with
  | .ret => []
  | .branch _ d => [r.off + r.len, r.off + r.len + d]
  | _ => [r.off + r.len]

private def tracked : List GPR := [.rdi, .rsi, .rdx, .rsp, .rax, .r8, .r9, .r10, .r11]

private def knownAt (off : Nat) : GPR → Bool
  | .rdi | .rsi | .rsp => true
  | .rdx => decide (off < 300)
  | .rax => decide (55 ≤ off ∧ off < 300)
  | .r8 => decide (75 ≤ off ∧ off < 300)
  | .r9 => decide (101 ≤ off ∧ off < 300)
  | .r10 => decide (127 ≤ off ∧ off < 300)
  | .r11 => decide (150 ≤ off ∧ off < 300)
  | _ => false

private def supportedCondition : Cc → Bool
  | .b | .ae | .a | .e | .ne => true
  | _ => false

private def preservesPublicRegisters (r : InstructionRow) : Bool :=
  decide (r.action.destination ≠ some .rdi ∧ r.action.destination ≠ some .rsp ∧
    (r.action.destination = some .rsi → r.off = 24) ∧
    (r.action.destination = some .rdx → 300 ≤ r.off) ∧
    (r.off = 24 → r.action = .move .rsi .rdx))

private def safeMemoryAccess (r : InstructionRow) : Bool :=
  match r.action with
  | .compareMem .rsi offset _ => decide (r.off < 24 ∧ (offset = 0 ∨ offset = 8))
  | .compareMem .rdi offset _ | .load _ offset =>
    decide (27 ≤ r.off ∧ r.off < 334 ∧ offset ∈ configOffsets ∧ offset + 8 ≤ 192)
  | .compareMem _ _ _ => false
  | .store off _ => decide (334 ≤ r.off ∧ r.off < 356 ∧ off + 8 ≤ 32)
  | _ => true

private def rowValid (r : InstructionRow) : Bool :=
  decide (0 < r.len ∧ r.off + r.len ≤ x86Image.length) &&
  (r.action.sources.all (knownAt r.off)) &&
  (r.successors.all (fun j =>
    ((instructionRows.map InstructionRow.off).contains j) &&
    tracked.all fun reg =>
      !knownAt j reg || knownAt r.off reg || decide (r.action.destination = some reg))) &&
  preservesPublicRegisters r && safeMemoryAccess r &&
  (match r.action with
   | .branch cc _ => supportedCondition cc
   | _ => true)

private theorem allRowsValid : instructionRows.all rowValid = true := by decide +kernel

private theorem listedRowValid {r : InstructionRow} (member : r ∈ instructionRows) :
    rowValid r = true := List.all_eq_true.mp allRowsValid r member

private theorem scalarRead (s : Cpu) (v : Scalar) (pc : Address) :
    s.readOperand .q pc v.operand = v.read s := by
  cases v with
  | reg r => exact readRegQ s r pc
  | imm n => exact readImmQ s n pc

private def Action.incoming (action : Action) (s : Cpu) : Option (GPR × Address) :=
  match action with
  | .load dst off => some (dst, s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off))
  | .immediate size dst v => some (dst, Value.writeView size (s.regs.get dst) (Value.trunc size v))
  | .move dst src => some (dst, s.regs.get src)
  | .mul dst src c => some (dst, (Value.imulPair .q (s.regs.get src) c).1)
  | .lea dst base index disp =>
    some (dst, s.regs.get base + ((index.map s.regs.get).getD 0) + disp)
  | .add dst c => some (dst, s.regs.get dst + c)
  | .and dst c => some (dst, s.regs.get dst &&& c)
  | .clear => some (.rax, 0)
  | _ => none

private def Action.updatedRegs (action : Action) (s : Cpu) : Regs :=
  match action.incoming s with
  | none => s.regs
  | some (dst, value) => s.regs.set dst value

private def Action.updatedMem (action : Action) (s : Cpu) : Mem :=
  match action with
  | .store off v => s.mem.writeSize .q (s.regs.rsi + BitVec.ofNat 64 off) (v.read s)
  | _ => s.mem

private def InstructionRow.next (r : InstructionRow) (s : Cpu) : Nat :=
  match r.action with
  | .branch cc d => if cc.eval s.flags then r.off + r.len + d else r.off + r.len
  | _ => r.off + r.len

private def Action.flags (action : Action) (s : Cpu) : Flags :=
  match action with
  | .compareMem b o v =>
    Flags.sub .q (s.mem.readSize .q (s.regs.get b + BitVec.ofNat 64 o)) (v.read s) s.flags
  | .compareReg lhs rhs => Flags.sub .q (s.regs.get lhs) (rhs.read s) s.flags
  | .test lhs rhs => Flags.logic .q (s.regs.get lhs &&& s.regs.get rhs) false s.flags
  | _ => s.flags

private structure StepFacts (r : InstructionRow) (s t : Cpu) (base : Address) : Prop where
  registers : t.regs = r.action.updatedRegs s
  memory : t.mem = r.action.updatedMem s
  position : t.rip = base + BitVec.ofNat 64 (r.next s)
  flags : r.action.setsCondition = true →
    t.flags.cf = (r.action.flags s).cf ∧ t.flags.zf = (r.action.flags s).zf

private theorem stepFacts {base : Address} {r : InstructionRow} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 r.off) (live : s.ms = none)
    (target : ∀ j ∈ r.successors, canonical (base + BitVec.ofNat 64 j) = true)
    (continues : r.instruction.op ≠ .ret) :
    StepFacts r s (step r.instruction s) base := by
  rcases r with ⟨off,len,act⟩
  have next : s.rip + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  cases act <;> simp only [InstructionRow.instruction, Action.op]
  case compareMem b o right =>
    have ordinary : right.operand.isMem = false := by cases right <;> rfl
    have action := memCmp s b (BitVec.ofNat 64 o) right.operand len live ordinary
    rw [action, scalarRead]
    exact ⟨rfl, rfl, next, fun _ => ⟨rfl, rfl⟩⟩
  case compareReg lhs rhs =>
    have ordinary : rhs.operand.locked = false := by cases rhs <;> rfl
    rw [regCmp s lhs rhs.operand len live ordinary, scalarRead]
    exact ⟨rfl, rfl, next, fun _ => ⟨rfl, rfl⟩⟩
  case test lhs rhs =>
    rw [testRegs s lhs rhs len live]
    exact ⟨rfl, rfl, next, fun _ => ⟨rfl, rfl⟩⟩
  case branch cc delta =>
    have jump : s.rip + BitVec.ofNat 64 len + BitVec.ofNat 64 delta =
        base + BitVec.ofNat 64 (off + len + delta) := by
      rw [next, BitVec.ofNat_add (off + len) delta, BitVec.add_assoc]
    have branchSafe : canonical (s.rip + BitVec.ofNat 64 len + BitVec.ofNat 64 delta) = true := by
      rw [jump]
      exact target _ (by simp [InstructionRow.successors])
    rw [conditional s cc _ len live branchSafe, jump, next]
    cases taken : cc.eval s.flags <;>
      simp only [InstructionRow.next, taken, Bool.false_eq_true, if_false, if_true] <;>
      exact ⟨rfl, rfl, (by simp [InstructionRow.next, taken, Cpu.setRip]), fun h => by cases h⟩
  case load dst o =>
    rw [regLoad s dst .rdi (BitVec.ofNat 64 o) len live]
    exact ⟨(by simp [Action.updatedRegs, Action.incoming, Cpu.setReg, Value.writeView, Regs.get]),
      rfl, next, fun h => by cases h⟩
  case immediate width dst val =>
    rw [regImmediate s width dst val len live]
    exact ⟨rfl, rfl, next, fun h => by cases h⟩
  case move dst src =>
    rw [regMove s dst src len live]
    exact ⟨(by simp [Action.updatedRegs, Action.incoming, Cpu.setReg, Value.writeView]),
      rfl, next, fun h => by cases h⟩
  case store offset scalar =>
    have notMemory : scalar.operand.isMem = false := by cases scalar <;> rfl
    rw [storeEffect _ _ _ _ live notMemory, scalarRead]
    exact ⟨rfl, rfl, next, fun h => by cases h⟩
  case mul dst src val =>
    have registers := imulRegs s dst src val len live
    have facts := imulFacts s dst src val len live
    refine ⟨?_, facts.1, facts.2.2.1.trans next, fun h => by cases h⟩
    exact registers.trans (by simp [Action.updatedRegs, Action.incoming, Cpu.setReg, Value.writeView])
  case lea dst b index disp =>
    have normalized :
        step ⟨.lea .q dst {base := some b, index := index, disp := disp},len⟩ s =
          (s.setReg .q dst (s.regs.get b + (index.map s.regs.get).getD 0 + disp)).setRip
            (s.rip + BitVec.ofNat 64 len) := by
      cases index <;> simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Scale.toVal]
    rw [normalized]
    exact ⟨(by simp [Action.updatedRegs, Action.incoming, Cpu.setReg, Value.writeView]),
      rfl, next, fun h => by cases h⟩
  case add dst val =>
    rw [addRegs _ _ _ _ live]
    exact ⟨(by simp [Action.updatedRegs, Action.incoming, Cpu.setReg, Cpu.setFlags, Value.writeView]),
      rfl, next, fun h => by cases h⟩
  case and dst val =>
    rw [andRegs _ _ _ _ live]
    exact ⟨(by simp [Action.updatedRegs, Action.incoming, Cpu.setReg, Cpu.setFlags, Value.writeView]),
      rfl, next, fun h => by cases h⟩
  case clear =>
    have normalized : (step ⟨.bin .xor .d (.reg .rax) (.reg .rax),len⟩ s).regs =
        s.regs.set .rax 0 ∧ (step ⟨.bin .xor .d (.reg .rax) (.reg .rax),len⟩ s).mem = s.mem ∧
        (step ⟨.bin .xor .d (.reg .rax) (.reg .rax),len⟩ s).rip = s.rip + BitVec.ofNat 64 len := by
      simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Flags.logic, Flags.fromResult]
    exact ⟨normalized.1, normalized.2.1, normalized.2.2.trans next, fun h => by cases h⟩
  case ret => exact (continues rfl).elim

private def roomTransition (r : InstructionRow) (j : Nat) : Bool :=
  decide (r.off < j) &&
  (if 11 ≤ j ∧ j < 356 ∧ r.off < 11 then
    decide (r.action = .branch .b 345 ∧ r.off = 5 ∧ j = 11)
   else true) &&
  (if 24 ≤ j ∧ j < 356 ∧ r.off < 24 then
    decide (r.action = .branch .b 338 ∧ r.off = 18 ∧ j = 24)
   else true) &&
  (if j = 5 then decide (r.off = 0 ∧ r.action = .compareMem .rsi 8 (.imm 32)) else true) &&
  (if j = 18 then decide (r.off = 11 ∧ r.action = .compareMem .rsi 0 (.imm 192)) else true)

private theorem checkedRoomTransitions :
    instructionRows.all (fun r => r.successors.all (roomTransition r)) = true := by decide +kernel

private theorem nextMember {r : InstructionRow} (s : Cpu) (continues : r.instruction.op ≠ .ret) :
    r.next s ∈ r.successors := by
  cases e : r.action <;> simp_all [InstructionRow.next, InstructionRow.successors,
    InstructionRow.instruction, Action.op]
  case branch cond disp => cases h : cond.eval s.flags <;> simp [h]


private theorem successorListed {r : InstructionRow} (listed : r ∈ instructionRows)
    {j : Nat} (member : j ∈ r.successors) :
    ∃ q ∈ instructionRows, q.off = j := by
  have props := listedRowValid listed
  have branches : r.successors.all (fun j =>
    ((instructionRows.map InstructionRow.off).contains j) &&
    tracked.all fun reg =>
      !knownAt j reg || knownAt r.off reg || decide (r.action.destination = some reg)) = true := by
    simp only [rowValid, Bool.and_eq_true] at props
    exact props.1.1.1.2
  have checks := (List.all_eq_true.mp branches) j member
  simp only [Bool.and_eq_true] at checks
  have member' := checks.1
  exact List.mem_map.mp (List.contains_iff_mem.mp member')

private theorem rowLength {r : InstructionRow} (listed : r ∈ instructionRows) :
    0 < r.len ∧ r.off + r.len ≤ x86Image.length := by
  have valid := listedRowValid listed
  simp only [rowValid, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.1.1.1.1.1

private theorem canonicalSuccessors {os : OS} {load : Load os.profile} {s : Cpu}
    (entry : Entry os load s) {r : InstructionRow} (listed : r ∈ instructionRows) :
    ∀ j ∈ r.successors, canonical (load.actualEntry + BitVec.ofNat 64 j) = true := by
  intro j member
  obtain ⟨n, valid, same⟩ := successorListed listed member
  have fits := rowLength valid
  exact entry.canonicalCode j (by omega)

private theorem roomTransitions {r : InstructionRow} (valid : r ∈ instructionRows)
    {j : Nat} (member : j ∈ r.successors) : roomTransition r j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp checkedRoomTransitions r valid) j member

private def outputShort (os : OS) (load : Load os.profile) (s : Cpu) : Prop :=
  (key os load s).outputExtent < resultSize

private def configShort (os : OS) (load : Load os.profile) (s : Cpu) : Prop :=
  (key os load s).configExtent < configPrefix

private instance (os : OS) (load : Load os.profile) (s : Cpu) :
    Decidable (outputShort os load s) := Nat.decLt _ _

private instance (os : OS) (load : Load os.profile) (s : Cpu) :
    Decidable (configShort os load s) := Nat.decLt _ _

private structure ScopedState (os : OS) (load : Load os.profile) (s : Cpu)
    (off : Nat) (q : Cpu) : Prop where
  position : q.rip = load.actualEntry + BitVec.ofNat 64 off
  code : memoryImage load.actualEntry q.mem = x86Image
  beforeStores : off < 334 → q.mem = s.mem
  configPtr : q.regs.rdi = s.regs.rdi
  stack : q.regs.rsp = s.regs.rsp
  extents : off < 24 → q.regs.rsi = s.regs.rsi
  output : 24 < off → off < 356 → q.regs.rsi = s.regs.rdx
  originalOutput : off < 300 → q.regs.rdx = s.regs.rdx
  roomForOutput : 11 ≤ off → off < 356 → ¬outputShort os load s
  roomForConfig : 24 ≤ off → off < 356 → ¬configShort os load s
  outputCarry : off = 5 → q.flags.cf = decide (outputShort os load s)
  configCarry : off = 18 → q.flags.cf = decide (configShort os load s)

private theorem scopeInitial {os : OS} {load : Load os.profile} {s : Cpu}
    (entry : Entry os load s) : ScopedState os load s 0 s := by
  refine ⟨?_, entry.code, fun _ => rfl, rfl, rfl, fun _ => rfl, ?_, fun _ => rfl,
    ?_, ?_, ?_, ?_⟩
  · rw [show load.actualEntry + BitVec.ofNat 64 0 = load.actualEntry from BitVec.add_zero _]
    exact entry.pc
  all_goals omega

private theorem scopedFetch {os : OS} {load : Load os.profile} {s q : Cpu}
    {r : InstructionRow} (listed : r ∈ instructionRows) (scope : ScopedState os load s r.off q) :
    fetch load.actualEntry q = some r.instruction := by
  have length := rowLength listed
  have fits : r.off < 2^64 := by
    have known : x86Image.length = 368 := rfl
    omega
  exact (fetchAt scope.code scope.position fits).trans (rowDecode listed)

private theorem unaffectedReg {a : Action} {s : Cpu} {reg : GPR}
    (keep : a.destination ≠ some reg) :
    (a.updatedRegs s).get reg = s.regs.get reg := by
  cases a <;> simp_all [Action.updatedRegs, Action.incoming, Action.destination,
    Regs.get_set_ne]

private theorem initiallyOutCarry {os : OS} {load : Load os.profile} {s : Cpu} :
    decide (outputShort os load s) =
      decide ((s.mem.readSize .q (s.regs.rsi + BitVec.ofNat 64 8)).toNat < (32 : Address).toNat) := by
  simp only [outputShort, key, publicView, resultSize, readWord_at]
  rfl

private theorem initiallyInCarry {os : OS} {load : Load os.profile} {s : Cpu} :
    decide (configShort os load s) =
      decide ((s.mem.readSize .q s.regs.rsi).toNat < (192 : Address).toNat) := by
  simp only [configShort, key, publicView, configPrefix, readWord_at]
  rw [show s.regs.rsi + BitVec.ofNat 64 0 = s.regs.rsi from BitVec.add_zero _]
  rfl

private theorem forwardScope {os : OS} {load : Load os.profile} {s q t : Cpu}
    (entry : Entry os load s) {r : InstructionRow} (listed : r ∈ instructionRows)
    (scope : ScopedState os load s r.off q) (facts : StepFacts r q t load.actualEntry)
    (continues : r.instruction.op ≠ .ret) :
    ScopedState os load s (r.next q) t := by
  let j := r.next q
  have member : j ∈ r.successors := nextMember q continues
  have moves := roomTransitions listed member
  have forward : r.off < j := by
    simp only [roomTransition, Bool.and_eq_true, decide_eq_true_eq] at moves
    exact moves.1.1.1.1
  have roomOutput (lo : 11 ≤ j) (hi : j < 356) : ¬outputShort os load s := by
    by_cases fromChecked : 11 ≤ r.off
    · exact scope.roomForOutput fromChecked (by omega)
    · have cross : 11 ≤ j ∧ j < 356 ∧ r.off < 11 := ⟨lo, hi, by omega⟩
      have gate : r.action = .branch .b 345 ∧ r.off = 5 ∧ j = 11 := by
        simp only [roomTransition, Bool.and_eq_true, if_pos cross, decide_eq_true_eq] at moves
        exact moves.1.1.1.2
      have carry := scope.outputCarry gate.2.1
      have fall : Cc.eval .b q.flags = false := by
        cases h : Cc.eval .b q.flags with
        | false => rfl
        | true =>
          have jump : j = r.off + r.len + 345 := by
            simp [j, InstructionRow.next, gate.1, h]
          omega
      exact of_decide_eq_false (carry.symm.trans fall)
  have roomConfig (lo : 24 ≤ j) (hi : j < 356) : ¬configShort os load s := by
    by_cases fromChecked : 24 ≤ r.off
    · exact scope.roomForConfig fromChecked (by omega)
    · have cross : 24 ≤ j ∧ j < 356 ∧ r.off < 24 := ⟨lo, hi, by omega⟩
      have gate : r.action = .branch .b 338 ∧ r.off = 18 ∧ j = 24 := by
        simp only [roomTransition, Bool.and_eq_true, if_pos cross, decide_eq_true_eq] at moves
        exact moves.1.1.2
      have carry := scope.configCarry gate.2.1
      have fall : Cc.eval .b q.flags = false := by
        cases h : Cc.eval .b q.flags with
        | false => rfl
        | true =>
          have jump : j = r.off + r.len + 338 := by
            simp [j, InstructionRow.next, gate.1, h]
          omega
      exact of_decide_eq_false (carry.symm.trans fall)
  have baselines := listedRowValid listed
  simp only [rowValid, Bool.and_eq_true] at baselines
  have registers := baselines.1.1.2
  simp only [preservesPublicRegisters, decide_eq_true_eq] at registers
  have memory := baselines.1.2
  have keep (reg : GPR) (different : r.action.destination ≠ some reg) :
      t.regs.get reg = q.regs.get reg := by
    rw [facts.registers, unaffectedReg different]
  have stays (notStore : ∀ off v, r.action ≠ .store off v) : t.mem = q.mem := by
    rw [facts.memory]
    cases act : r.action <;> simp [act, Action.updatedMem]
    exact (notStore _ _ act).elim
  have codePreserved : memoryImage load.actualEntry t.mem = x86Image := by
    cases a : r.action with
    | store off val =>
      have bounds : 334 ≤ r.off ∧ r.off < 356 ∧ off + 8 ≤ 32 := by
        simpa [safeMemoryAccess, a] using memory
      have out : q.regs.rsi = s.regs.rdx := scope.output (by omega) bounds.2.1
      have room : resultSize ≤ (key os load s).outputExtent :=
        Nat.le_of_not_gt (scope.roomForOutput (by omega) bounds.2.1)
      rw [facts.memory, a, ← scope.code]
      apply List.map_congr_left
      intro i present
      change UInt8.ofBitVec ((q.mem.writeN (q.regs.rsi + BitVec.ofNat 64 off) (val.read q) 8).read
        (load.actualEntry + BitVec.ofNat 64 i)) = _
      rw [writeNOutside]
      intro k within
      rw [out, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact disjointAddresses entry.codeExtent entry.outputExtent entry.outputCode i (off+k)
        (List.mem_range.mp present) (by unfold resultSize at room; omega)
    | _ => rw [stays (by simp [a] ), scope.code]
  refine ⟨facts.position, codePreserved, ?_, ?_, ?_, ?_, ?_, ?_, roomOutput, roomConfig, ?_, ?_⟩
  · intro before
    rw [stays, scope.beforeStores (by omega)]
    intro off val equal
    have h : 334 ≤ r.off ∧ r.off < 356 ∧ off + 8 ≤ 32 := by
      simpa [safeMemoryAccess, equal] using memory
    omega
  · exact (keep .rdi registers.1).trans scope.configPtr
  · exact (keep .rsp registers.2.1).trans scope.stack
  · intro early
    have distinct : r.action.destination ≠ some .rsi := by
      intro h
      have impossible := registers.2.2.1 h
      omega
    exact (keep .rsi distinct).trans (scope.extents (by omega))
  · intro past beforeFail
    by_cases atMove : r.off = 24
    · have mover := registers.2.2.2.2 atMove
      change t.regs.get .rsi = _
      rw [facts.registers, mover]
      simp only [Action.updatedRegs, Action.incoming, Regs.get_set_same]
      exact scope.originalOutput (by omega)
    · have crossed : 24 < r.off := by
        by_cases early : r.off < 24
        · have cross : 24 ≤ j ∧ j < 356 ∧ r.off < 24 := ⟨by omega, beforeFail, early⟩
          simp only [roomTransition, Bool.and_eq_true, if_pos cross, decide_eq_true_eq] at moves
          have equal := moves.1.1.2.2.2
          omega
        · omega
      have distinct : r.action.destination ≠ some .rsi := by
        exact fun h => atMove (registers.2.2.1 h)
      exact (keep .rsi distinct).trans (scope.output crossed (by omega))
  · intro early
    have distinct : r.action.destination ≠ some .rdx := by
      intro h
      have tooLate := registers.2.2.2.1 h
      omega
    exact (keep .rdx distinct).trans (scope.originalOutput (by omega))
  · intro atGate
    change j = 5 at atGate
    have predecessor : r.off = 0 ∧ r.action = .compareMem .rsi 8 (.imm 32) := by
      simp only [roomTransition, Bool.and_eq_true, if_pos atGate, decide_eq_true_eq] at moves
      exact moves.1.2
    have flags := (facts.flags (by rw [predecessor.2]; rfl)).1
    rw [flags, predecessor.2]
    simp only [Action.flags, Scalar.read, cmpCarry, Regs.get]
    rw [initiallyOutCarry, scope.beforeStores (by omega), scope.extents (by omega)]
  · intro atGate
    change j = 18 at atGate
    have predecessor : r.off = 11 ∧ r.action = .compareMem .rsi 0 (.imm 192) := by
      simp only [roomTransition, Bool.and_eq_true, if_pos atGate, decide_eq_true_eq] at moves
      exact moves.2
    have flags := (facts.flags (by rw [predecessor.2]; rfl)).1
    rw [flags, predecessor.2]
    simp only [Action.flags, Scalar.read, cmpCarry, Regs.get]
    rw [initiallyInCarry, scope.beforeStores (by omega), scope.extents (by omega),
      show s.regs.rsi + BitVec.ofNat 64 0 = s.regs.rsi from BitVec.add_zero _]

private def Action.reads (a : Action) (s : Cpu) : List Event :=
  match a with
  | .compareMem base off _ => [⟨.read, s.regs.get base + BitVec.ofNat 64 off, 8⟩]
  | .load _ off => [⟨.read, s.regs.rdi + BitVec.ofNat 64 off, 8⟩]
  | .ret => [⟨.read, s.regs.rsp, 8⟩]
  | _ => []

private def Action.writes (a : Action) (s : Cpu) : List Event :=
  match a with
  | .store off _ => [⟨.write, s.regs.rsi + BitVec.ofNat 64 off, 8⟩]
  | _ => []

private theorem observeRow (r : InstructionRow) (s : Cpu) :
    observe s r.instruction =
      ⟨s.rip, [⟨.fetch, s.rip, r.len⟩], r.action.reads s, r.action.writes s⟩ := by
  cases action : r.action <;> simp [observe, InstructionRow.instruction, Action.op, action,
    Action.reads, Action.writes, Ea.addr, Ea.offset, Regs.get, Size.bytes]
  case store offset v => cases v <;> rfl

private theorem intervalFits {base : Address} {size offset width : Nat} {access : Access}
    (region : (Region.mk base size).Valid) (inside : offset + width ≤ size) (positive : 0 < width) :
    Fits ⟨base,size⟩ ⟨access, base + BitVec.ofNat 64 offset, width⟩ := by
  change base.toNat + size ≤ 2^64 at region
  have small : offset < 2^64 := by omega
  have sum : base.toNat + offset < 2^64 := by omega
  unfold Fits
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
  omega

private theorem exactReadFits {base : Address} {size offset : Nat}
    (region : (Region.mk base size).Valid) (inside : offset + 8 ≤ size) :
    Fits ⟨base,size⟩ ⟨.read, base + BitVec.ofNat 64 offset, 8⟩ :=
  intervalFits region inside (by decide)

private theorem shrinkValid {base : Address} {size smaller : Nat}
    (valid : (Region.mk base size).Valid) (within : smaller ≤ size) :
    (Region.mk base smaller).Valid := by
  change base.toNat + size ≤ 2^64 at valid
  change base.toNat + smaller ≤ 2^64
  omega

private theorem stackWidth (os : OS) : os.profile.stack = 8 := by cases os <;> decide

private theorem rowSafety {os : OS} {load : Load os.profile} {s q : Cpu}
    (entry : Entry os load s) {r : InstructionRow} (listed : r ∈ instructionRows)
    (scope : ScopedState os load s r.off q) :
    Footprint os.profile x86Image (key os load s) [observe q r.instruction] ∧
      (registered os).allowedReads load s [observe q r.instruction] := by
  let k := key os load s
  have safe := listedRowValid listed
  simp only [rowValid, Bool.and_eq_true] at safe
  have safeAccess := safe.1.2
  let allowed (e : Event) := (∃ i ∈ configOffsets, e.address = k.configBase + BitVec.ofNat 64 i ∧ e.width = 8) ∨
    (e.address = k.extentBase ∨ e.address = k.extentBase + 8) ∧ e.width = 8 ∨
    os.profile.stack = 8 ∧ e.address = k.stack ∧ e.width = 8
  have configRead (off : Nat) (early : 27 ≤ r.off) (late : r.off < 334)
      (listedField : off ∈ configOffsets) (within : off + 8 ≤ 192) :
      let event : Event := ⟨.read, q.regs.rdi + BitVec.ofNat 64 off,8⟩
      Fits ⟨k.configBase, min k.configExtent configPrefix⟩ event ∧ allowed event := by
    have room : configPrefix ≤ k.configExtent :=
      Nat.le_of_not_gt (scope.roomForConfig (by omega) (by omega))
    have base : q.regs.rdi = k.configBase := scope.configPtr
    simp only [base, Nat.min_eq_right room]
    exact ⟨exactReadFits (shrinkValid entry.configExtent room) within,
      Or.inl ⟨off, listedField, rfl, rfl⟩⟩
  have readDescription : ∀ e ∈ r.action.reads q, e.kind = .read ∧
      (Fits ⟨k.configBase, min k.configExtent configPrefix⟩ e ∨
       Fits ⟨k.extentBase,16⟩ e ∨ Fits ⟨k.stack,os.profile.stack⟩ e) ∧ allowed e := by
    cases a : r.action <;> simp only [Action.reads, a, List.mem_singleton, List.not_mem_nil, false_implies, forall_const]
    all_goals try exact fun _ => True.intro
    case compareMem b off v =>
      intro e event
      subst e
      cases b <;> simp [safeMemoryAccess, a] at safeAccess
      case rdi =>
        obtain ⟨fits, known⟩ := configRead off safeAccess.1 safeAccess.2.1 safeAccess.2.2.1 (by omega)
        exact ⟨rfl, .inl fits, known⟩
      case rsi =>
        have h : r.off < 24 ∧ (off = 0 ∨ off = 8) := safeAccess
        have base : q.regs.rsi = k.extentBase := scope.extents h.1
        have room : off + 8 ≤ 16 := by rcases h.2 with rfl | rfl <;> decide
        have actual : (q.regs.get .rsi) + BitVec.ofNat 64 off = k.extentBase + BitVec.ofNat 64 off := by rw [← base]; rfl
        rw [actual]
        refine ⟨rfl, .inr (.inl (exactReadFits entry.extentExtent room)), .inr (.inl ⟨?_, rfl⟩)⟩
        rcases h.2 with rfl | rfl
        · exact Or.inl (BitVec.add_zero _)
        · exact Or.inr rfl
    case load dst off =>
      intro e event
      subst e
      simp [safeMemoryAccess, a] at safeAccess
      obtain ⟨fits, known⟩ := configRead off safeAccess.1 safeAccess.2.1 safeAccess.2.2.1 (by omega)
      exact ⟨rfl, .inl fits, known⟩
    case ret =>
      intro e event
      subst e
      have address : q.regs.rsp = k.stack := scope.stack
      rw [address, stackWidth]
      have start : k.stack + BitVec.ofNat 64 0 = k.stack := BitVec.add_zero _
      have fit : Fits ⟨k.stack,8⟩ ⟨.read,k.stack,8⟩ := by
        rw [← show (Event.mk .read (k.stack + BitVec.ofNat 64 0) 8) = ⟨.read, k.stack, 8⟩ by rw [start]]
        exact exactReadFits entry.stackExtent (offset := 0) (by decide)
      exact ⟨rfl, .inr (.inr fit), .inr (.inr ⟨stackWidth os, rfl, rfl⟩)⟩
  have storeDescription : ∀ e ∈ r.action.writes q, e.kind = .write ∧
      Fits ⟨k.outputBase,min k.outputExtent resultSize⟩ e := by
    cases a : r.action <;> simp only [Action.writes, a, List.mem_singleton, List.not_mem_nil, false_implies, forall_const]
    all_goals try exact fun _ => True.intro
    case store off scalar =>
      intro e event
      subst e
      have valid : 334 ≤ r.off ∧ r.off < 356 ∧ off + 8 ≤ 32 := by
        simpa only [safeMemoryAccess, a, decide_eq_true_eq] using safe.1.2
      have out : q.regs.rsi = k.outputBase := scope.output (by omega) valid.2.1
      have room : resultSize ≤ k.outputExtent :=
        Nat.le_of_not_gt (scope.roomForOutput (by omega) valid.2.1)
      simp only [out, Nat.min_eq_right room]
      exact ⟨trivial, intervalFits (shrinkValid entry.outputExtent room) valid.2.2 (by decide)⟩
  have fetchDescription : ∀ e ∈ (observe q r.instruction).fetch, e.kind = .fetch ∧
      Fits ⟨k.entry,x86Image.length⟩ e := by
    rw [observeRow]
    intro e event
    have e' : e = ⟨.fetch, q.rip, r.len⟩ := List.mem_singleton.mp event
    subst e
    rw [scope.position]
    have length := rowLength listed
    exact ⟨rfl, intervalFits entry.codeExtent length.2 length.1⟩
  constructor
  · intro o observation
    have e : o = observe q r.instruction := List.mem_singleton.mp observation
    subst o
    refine ⟨fetchDescription, ?_, ?_⟩
    · intro event known
      rw [observeRow] at known
      exact ⟨(readDescription event known).1, (readDescription event known).2.1⟩
    · rw [observeRow]
      exact storeDescription
  · intro o observation
    have e : o = observe q r.instruction := List.mem_singleton.mp observation
    subst o
    rw [observeRow]
    exact fun event known => (readDescription event known).2.2

private def initialInstruction : InstructionRow := ⟨0,5,.compareMem .rsi 8 (.imm 32)⟩

private theorem initialListed : initialInstruction ∈ instructionRows := by decide

/-- Fetched first-return executions touch only the linked code, admitted buffers and return word. -/
theorem accesses {os : OS} {load : Load os.profile} {s t : Cpu} {trace}
    (entry : Entry os load s) (run : Fetched load.actualEntry s trace t) :
    Footprint os.profile x86Image (key os load s) trace ∧
      (registered os).allowedReads load s trace := by
  have all {q t : Cpu} {trace} (run : Fetched load.actualEntry q trace t)
      {row : InstructionRow} (listed : row ∈ instructionRows)
      (scope : ScopedState os load s row.off q) :
      Footprint os.profile x86Image (key os load s) trace ∧
        (registered os).allowedReads load s trace := by
    induction run generalizing row with
    | ret live loaded _ =>
      cases Option.some.inj (loaded.symm.trans (scopedFetch listed scope))
      exact rowSafety entry listed scope
    | next live loaded ordinary run ih =>
      cases Option.some.inj (loaded.symm.trans (scopedFetch listed scope))
      have head := rowSafety entry listed scope
      have facts := stepFacts scope.position live (canonicalSuccessors entry listed) ordinary
      have advanced := forwardScope entry listed scope facts ordinary
      obtain ⟨next, nextListed, pos⟩ := successorListed listed (nextMember _ ordinary)
      have nextScope : ScopedState os load s next.off (step row.instruction _) := pos ▸ advanced
      have tail := ih nextListed nextScope
      exact ⟨fun o m => (List.mem_cons.mp m).elim
        (fun h => head.1 o (List.mem_singleton.mpr h)) (tail.1 o),
        fun o m => (List.mem_cons.mp m).elim
          (fun h => head.2 o (List.mem_singleton.mpr h)) (tail.2 o)⟩
  exact all run initialListed (scopeInitial entry)

private def branchOffsets : List Nat :=
  [5,18,34,45,59,65,78,91,104,117,134,153,166,176,189,198,208,228,238,244,254,264,277,290,298]

private def Action.writeInputs : Action → List GPR
  | .move _ src | .mul _ src _ => [src]
  | .lea _ base idx _ => base :: idx.toList
  | .add dst _ | .and dst _ | .immediate .w dst _ | .immediate .b dst _ => [dst]
  | _ => []

private def pairedRowSafety (r : InstructionRow) : Bool :=
  (r.action.branching == branchOffsets.contains r.off) &&
  r.successors.all (fun next =>
    (!branchOffsets.contains next || r.action.setsCondition) &&
    (match r.action.destination with
     | none => true
     | some dst => !knownAt next dst || (r.action.writeInputs.all (knownAt r.off))))

private theorem checkedPairRows : instructionRows.all pairedRowSafety = true := by decide +kernel

private theorem branchKnown {r : InstructionRow} (member : r ∈ instructionRows)
    (branch : r.action.branching = true) : r.off ∈ branchOffsets := by
  have good := List.all_eq_true.mp checkedPairRows r member
  simp only [pairedRowSafety, Bool.and_eq_true, beq_iff_eq] at good
  exact List.contains_iff_mem.mp (good.1.symm.trans branch)

private theorem successorNeedsFlags {r : InstructionRow} (member : r ∈ instructionRows)
    {next : Nat} (successor : next ∈ r.successors) (conditional : next ∈ branchOffsets) :
    r.action.setsCondition = true := by
  have good := List.all_eq_true.mp checkedPairRows r member
  simp only [pairedRowSafety, Bool.and_eq_true] at good
  have flags := (List.all_eq_true.mp good.2) next successor
  simp [List.contains_iff_mem.mpr conditional] at flags
  exact flags.1.resolve_left (fun h => h conditional)

private theorem writtenSources {r : InstructionRow} (member : r ∈ instructionRows)
    {next : Nat} (successor : next ∈ r.successors) {dst : GPR}
    (destination : r.action.destination = some dst) (known : knownAt next dst = true) :
    ∀ reg ∈ r.action.writeInputs, knownAt r.off reg = true := by
  have good := List.all_eq_true.mp checkedPairRows r member
  simp only [pairedRowSafety, Bool.and_eq_true] at good
  have writes := (List.all_eq_true.mp good.2) next successor
  simp only [Bool.and_eq_true, destination, known, Bool.not_true, Bool.false_or] at writes
  exact List.all_eq_true.mp writes.2

private theorem priorRegister {r : InstructionRow} (member : r ∈ instructionRows)
    {j : Nat} (next : j ∈ r.successors) {reg : GPR} (known : knownAt j reg = true)
    (notWritten : r.action.destination ≠ some reg) : knownAt r.off reg = true := by
  have inList : reg ∈ tracked := by cases reg <;> simp [knownAt, tracked] at known ⊢
  have checks := listedRowValid member
  simp only [rowValid, Bool.and_eq_true] at checks
  have facts := List.all_eq_true.mp checks.1.1.1.2 j next
  simp only [Bool.and_eq_true] at facts
  have register := List.all_eq_true.mp facts.2 reg inList
  have keep : decide (r.action.destination = some reg) = false := decide_eq_false notWritten
  simpa only [known, Bool.not_true, Bool.false_or, Bool.or_false, keep] using register

private structure PublicPair (off : Nat) (q r : Cpu) : Prop where
  regs : ∀ reg, knownAt off reg = true → q.regs.get reg = r.regs.get reg
  flags : off ∈ branchOffsets → q.flags.cf = r.flags.cf ∧ q.flags.zf = r.flags.zf

private theorem initialPair {os : OS} {load : Load os.profile} {s t : Cpu}
    (sameKey : key os load s = key os load t) : PublicPair 0 s t := by
  refine ⟨?_, fun h => ((show ¬0 ∈ branchOffsets by decide) h).elim⟩
  intro reg known
  cases reg <;> simp [knownAt] at known
  · exact congrArg Registered.Public.outputBase sameKey
  · exact congrArg Registered.Public.stack sameKey
  · exact congrArg Registered.Public.extentBase sameKey
  · exact congrArg Registered.Public.configBase sameKey

private theorem knownConfigWord {os : OS} {load : Load os.profile} {s t : Cpu}
    (sameKey : key os load s = key os load t) (off : Nat) (used : off ∈ configOffsets)
    (outputRoom : resultSize ≤ (key os load s).outputExtent)
    (configRoom : configPrefix ≤ (key os load s).configExtent) :
    s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) =
      t.mem.readSize .q (t.regs.rdi + BitVec.ofNat 64 off) := by
  have outputSame := congrArg Registered.Public.outputExtent sameKey
  have configSame := congrArg Registered.Public.configExtent sameKey
  have words := congrArg Registered.Public.configWords sameKey
  have left : configPrefix ≤ (key os load s).configExtent ∧ resultSize ≤ (key os load s).outputExtent :=
    ⟨configRoom, outputRoom⟩
  have right : configPrefix ≤ (key os load t).configExtent ∧ resultSize ≤ (key os load t).outputExtent :=
    ⟨configSame ▸ configRoom, outputSame ▸ outputRoom⟩
  have mapped : configOffsets.map (readWord (byteAt s s.regs.rdi)) =
      configOffsets.map (readWord (byteAt t t.regs.rdi)) := by
    simp only [key, publicView] at words left right
    rwa [if_pos left, if_pos right] at words
  have atOff : readWord (byteAt s s.regs.rdi) off = readWord (byteAt t t.regs.rdi) off :=
    List.map_inj_left.mp mapped off used
  rw [readWord_at s s.regs.rdi off, readWord_at t t.regs.rdi off] at atOff
  exact BitVec.eq_of_toNat_eq atOff

private theorem knownExtentWord {os : OS} {load : Load os.profile} {s t : Cpu}
    (sameKey : key os load s = key os load t) (off : Nat) (used : off = 0 ∨ off = 8) :
    s.mem.readSize .q (s.regs.rsi + BitVec.ofNat 64 off) =
      t.mem.readSize .q (t.regs.rsi + BitVec.ofNat 64 off) := by
  apply BitVec.eq_of_toNat_eq
  rw [← readWord_at s s.regs.rsi off, ← readWord_at t t.regs.rsi off]
  rcases used with rfl | rfl
  · simpa only [key, publicView] using congrArg Registered.Public.configExtent sameKey
  · simpa only [key, publicView] using congrArg Registered.Public.outputExtent sameKey

private theorem matchingInput {os : OS} {load : Load os.profile} {s t q x : Cpu}
    (sameKey : key os load s = key os load t) {r : InstructionRow}
    (ls : ScopedState os load s r.off q) (rs : ScopedState os load t r.off x)
    (b : GPR) (field : Nat)
    (safe : (b = .rsi ∧ r.off < 24 ∧ (field = 0 ∨ field = 8)) ∨
      (b = .rdi ∧ 27 ≤ r.off ∧ r.off < 334 ∧ field ∈ configOffsets ∧ field + 8 ≤ 192)) :
    q.mem.readSize .q (q.regs.get b + BitVec.ofNat 64 field) =
      x.mem.readSize .q (x.regs.get b + BitVec.ofNat 64 field) := by
  rcases safe with ⟨rfl, phase, slot⟩ | ⟨rfl, early, beforeStore, slot, _⟩
  · simp only [Regs.get, ls.extents phase, rs.extents phase,
      ls.beforeStores (by omega), rs.beforeStores (by omega)]
    exact knownExtentWord sameKey field slot
  · simp only [Regs.get, ls.configPtr, rs.configPtr, ls.beforeStores beforeStore, rs.beforeStores beforeStore]
    exact knownConfigWord sameKey field slot
      (Nat.le_of_not_gt (ls.roomForOutput (by omega) (by omega)))
      (Nat.le_of_not_gt (ls.roomForConfig (by omega) (by omega)))

private theorem matchedCompareMem {os : OS} {load : Load os.profile} {s t q x : Cpu}
    (sameKey : key os load s = key os load t) {r : InstructionRow} (listed : r ∈ instructionRows)
    (ls : ScopedState os load s r.off q) (rs : ScopedState os load t r.off x)
    {b : GPR} {field : Nat} {v : Scalar} (e : r.action = .compareMem b field v) :
    q.mem.readSize .q (q.regs.get b + BitVec.ofNat 64 field) =
      x.mem.readSize .q (x.regs.get b + BitVec.ofNat 64 field) := by
  apply matchingInput sameKey ls rs b field
  have valid := listedRowValid listed
  simp only [rowValid, Bool.and_eq_true] at valid
  have checked := valid.1.2
  cases b <;> simp [safeMemoryAccess, e] at checked ⊢
  all_goals exact checked

private theorem matchedLoad {os : OS} {load : Load os.profile} {s t q x : Cpu}
    (sameKey : key os load s = key os load t) {r : InstructionRow} (listed : r ∈ instructionRows)
    (ls : ScopedState os load s r.off q) (rs : ScopedState os load t r.off x)
    {dst : GPR} {field : Nat} (e : r.action = .load dst field) :
    q.mem.readSize .q (q.regs.rdi + BitVec.ofNat 64 field) =
      x.mem.readSize .q (x.regs.rdi + BitVec.ofNat 64 field) := by
  have valid := listedRowValid listed
  simp only [rowValid, Bool.and_eq_true] at valid
  have safe : 27 ≤ r.off ∧ r.off < 334 ∧ field ∈ configOffsets ∧ field + 8 ≤ 192 := by
    simpa only [safeMemoryAccess, e, decide_eq_true_eq] using valid.1.2
  exact matchingInput sameKey ls rs .rdi field (.inr ⟨rfl, safe⟩)

private theorem sourceReg {r : InstructionRow} (listed : r ∈ instructionRows)
    {reg : GPR} (used : reg ∈ r.action.sources) : knownAt r.off reg = true := by
  have facts := listedRowValid listed
  simp only [rowValid, Bool.and_eq_true] at facts
  exact List.all_eq_true.mp facts.1.1.1.1.2 reg used

private theorem sameScalar {q x : Cpu} {off : Nat} (pair : PublicPair off q x) (v : Scalar)
    (known : ∀ reg ∈ v.source, knownAt off reg = true) :
    v.read q = v.read x := by
  cases v with
  | reg r => exact pair.regs r (known r (by simp [Scalar.source]))
  | imm v => rfl

private theorem sameObserved {r : InstructionRow} (listed : r ∈ instructionRows)
    {q x : Cpu} (pairs : PublicPair r.off q x) (samePC : q.rip = x.rip) :
    observe q r.instruction = observe x r.instruction := by
  rw [observeRow, observeRow, samePC]
  have cfg : q.regs.rdi = x.regs.rdi := pairs.regs .rdi rfl
  have output : q.regs.rsi = x.regs.rsi := pairs.regs .rsi rfl
  have stack : q.regs.rsp = x.regs.rsp := pairs.regs .rsp rfl
  cases a : r.action <;> simp [a, Action.reads, Action.writes, cfg, output, stack]
  case compareMem base offset rhs =>
    have used : base ∈ r.action.sources := by simp [a, Action.sources]
    exact pairs.regs base (sourceReg listed used)

private theorem sameConditionBits {os : OS} {load : Load os.profile} {s t q x : Cpu}
    (sameKey : key os load s = key os load t) {r : InstructionRow} (listed : r ∈ instructionRows)
    (ls : ScopedState os load s r.off q) (rs : ScopedState os load t r.off x)
    (pair : PublicPair r.off q x) (sets : r.action.setsCondition = true) :
    (r.action.flags q).cf = (r.action.flags x).cf ∧
      (r.action.flags q).zf = (r.action.flags x).zf := by
  have src : ∀ g ∈ r.action.sources, q.regs.get g = x.regs.get g :=
    fun g h => pair.regs g (sourceReg listed h)
  cases action : r.action <;> simp only [action, Action.setsCondition, Bool.false_eq_true] at sets
  all_goals try exact False.elim sets
  case compareMem base off rhs =>
    have readSame := matchedCompareMem sameKey listed ls rs action
    have rhsSame := sameScalar pair rhs (fun g member => sourceReg listed (by simp [action, Action.sources, member]))
    simp only [action, Action.flags, cmpCarry, cmpZero, readSame, rhsSame, and_self]
  case compareReg lhs rhs =>
    have lhsSame := src lhs (by simp [action, Action.sources])
    have rhsSame := sameScalar pair rhs (fun g member => sourceReg listed (by simp [action, Action.sources, member]))
    simp only [action, Action.flags, cmpCarry, cmpZero, lhsSame, rhsSame, and_self]
  case test lhs rhs =>
    have lhsSame := src lhs (by simp [action, Action.sources])
    have rhsSame := src rhs (by simp [action, Action.sources])
    simp [action, Action.flags, lhsSame, rhsSame, Flags.logic, Flags.fromResult]

private theorem selectedCondition {cc : Cc} (supported : supportedCondition cc = true)
    {a b : Flags} (carry : a.cf = b.cf) (zero : a.zf = b.zf) :
    cc.eval a = cc.eval b := by
  cases cc <;> simp_all [supportedCondition, Cc.eval]

private theorem sameNext {r : InstructionRow} (listed : r ∈ instructionRows)
    {q x : Cpu} (pair : PublicPair r.off q x) : r.next q = r.next x := by
  cases action : r.action <;> simp [InstructionRow.next, action]
  case branch cc d =>
    have good := listedRowValid listed
    simp only [rowValid, Bool.and_eq_true, action] at good
    have selected := pair.flags (branchKnown listed (by rw [action]; rfl))
    rw [selectedCondition good.2 selected.1 selected.2]

private theorem writtenRegSame {os : OS} {load : Load os.profile} {s t q x : Cpu}
    (sameKey : key os load s = key os load t) {r : InstructionRow} (listed : r ∈ instructionRows)
    (ls : ScopedState os load s r.off q) (rs : ScopedState os load t r.off x)
    (pair : PublicPair r.off q x)
    {dst : GPR} (written : r.action.destination = some dst)
    (available : ∀ g ∈ r.action.writeInputs, knownAt r.off g = true) :
    (r.action.updatedRegs q).get dst = (r.action.updatedRegs x).get dst := by
  have sources : ∀ g ∈ r.action.writeInputs, q.regs.get g = x.regs.get g :=
    fun g h => pair.regs g (available g h)
  cases action : r.action <;> simp only [action, Action.destination, Option.some.injEq,
    reduceCtorEq] at written
  all_goals try exact False.elim written
  case load reg off =>
    subst reg
    have readEq := matchedLoad sameKey listed ls rs action
    simp [action, Action.updatedRegs, Action.incoming, readEq]
  case immediate size reg v =>
    subst reg
    cases size <;> simp [action, Action.updatedRegs, Action.incoming, Value.writeView]
    all_goals
      have h := sources dst (by simp [action, Action.writeInputs])
      rw [h]
  case move reg src =>
    subst reg
    have h := sources src (by simp [action, Action.writeInputs])
    simp [action, Action.updatedRegs, Action.incoming, h]
  case mul reg src c =>
    subst reg
    have h := sources src (by simp [action, Action.writeInputs])
    simp [action, Action.updatedRegs, Action.incoming, h]
  case lea reg b index d =>
    subst reg
    have base := sources b (by simp [action, Action.writeInputs])
    cases index with
    | none => simp [action, Action.updatedRegs, Action.incoming, base]
    | some i =>
      have index := sources i (by simp [action, Action.writeInputs])
      simp [action, Action.updatedRegs, Action.incoming, base, index]
  case add reg v =>
    subst reg
    have h := sources dst (by simp [action, Action.writeInputs])
    simp [action, Action.updatedRegs, Action.incoming, h]
  case and reg v =>
    subst reg
    have h := sources dst (by simp [action, Action.writeInputs])
    simp [action, Action.updatedRegs, Action.incoming, h]
  case clear =>
    subst dst
    simp [action, Action.updatedRegs, Action.incoming]

private theorem forwardPair {os : OS} {load : Load os.profile} {s t q x q' x' : Cpu}
    (sameKey : key os load s = key os load t) {r : InstructionRow} (listed : r ∈ instructionRows)
    (ls : ScopedState os load s r.off q) (rs : ScopedState os load t r.off x)
    (pair : PublicPair r.off q x)
    (lStep : StepFacts r q q' load.actualEntry) (rStep : StepFacts r x x' load.actualEntry)
    (ordinary : r.instruction.op ≠ .ret) :
    PublicPair (r.next q) q' x' := by
  have next := nextMember q ordinary
  refine ⟨?_, ?_⟩
  · intro g known
    rw [lStep.registers, rStep.registers]
    by_cases written : r.action.destination = some g
    · exact writtenRegSame sameKey listed ls rs pair written (writtenSources listed next written known)
    · rw [unaffectedReg written, unaffectedReg written]
      exact pair.regs g (priorRegister listed next known written)
  · intro branch
    have sets := successorNeedsFlags listed next branch
    have flags := sameConditionBits sameKey listed ls rs pair sets
    exact ⟨(lStep.flags sets).1.trans (flags.1.trans (rStep.flags sets).1.symm),
      (lStep.flags sets).2.trans (flags.2.trans (rStep.flags sets).2.symm)⟩

/-- Two admitted calls with equal public fields retire the same linked observations. -/
theorem publicTrace (os : OS) : (registered os).publicTrace := by
  intro load s t trace other final observations ⟨entry⟩ ⟨otherEntry⟩ sameKey run otherRun
  have paired {q result : Cpu} {trace} (run : Fetched load.actualEntry q trace result)
      {x final : Cpu} {observations} (otherRun : Fetched load.actualEntry x observations final)
      {row : InstructionRow} (listed : row ∈ instructionRows)
      (ls : ScopedState os load s row.off q) (rs : ScopedState os load other row.off x)
      (pair : PublicPair row.off q x) : trace = observations := by
    induction run generalizing x final observations row with
    | ret live ld returning =>
      cases otherRun with
      | ret live' ld' returning' =>
        cases Option.some.inj (ld.symm.trans (scopedFetch listed ls))
        cases Option.some.inj (ld'.symm.trans (scopedFetch listed rs))
        exact congrArg (fun o => [o]) (sameObserved listed pair (ls.position.trans rs.position.symm))
      | next live' ld' ordinary' _ =>
        cases Option.some.inj (ld.symm.trans (scopedFetch listed ls))
        cases Option.some.inj (ld'.symm.trans (scopedFetch listed rs))
        exact (ordinary' returning).elim
    | @next current _ _ _ live ld ordinary nextRun ih =>
      cases otherRun with
      | ret live' ld' returning' =>
        cases Option.some.inj (ld.symm.trans (scopedFetch listed ls))
        cases Option.some.inj (ld'.symm.trans (scopedFetch listed rs))
        exact (ordinary returning').elim
      | next live' ld' ordinary' tail =>
        cases Option.some.inj (ld.symm.trans (scopedFetch listed ls))
        cases Option.some.inj (ld'.symm.trans (scopedFetch listed rs))
        have seen := sameObserved listed pair (ls.position.trans rs.position.symm)
        have s1 := stepFacts ls.position live (canonicalSuccessors entry listed) ordinary
        have s2 := stepFacts rs.position live' (canonicalSuccessors otherEntry listed) ordinary'
        have next := nextMember current ordinary
        obtain ⟨newRow, newListed, position⟩ := successorListed listed next
        have ls' := forwardScope entry listed ls s1 ordinary
        have rs' := forwardScope otherEntry listed rs s2 ordinary'
        have same := sameNext listed pair
        have ps := forwardPair sameKey listed ls rs pair s1 s2 ordinary
        rw [← same] at rs'
        have tailSame := ih tail newListed (position ▸ ls') (position ▸ rs') (position ▸ ps)
        rw [seen, tailSame]
  exact paired run otherRun initialListed (scopeInitial entry) (scopeInitial otherEntry)
    (initialPair sameKey)

end Quic.Layout.X86_64
