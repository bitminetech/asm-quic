import Expected.QuicDropSpaceRecordsRISCV64SaveChain

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeRestore (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_LDSP (off,dst) => execute_C_LDSP off dst
    | .C_ADDI16SP off => execute_C_ADDI16SP off
    | .C_JR src => execute_C_JR src
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.LOAD (off,src,dst,false,8)) => execute_LOAD off src dst false 8
  | .ExecuteAs (.ITYPE (off,src,dst,.ADDI)) => execute_ITYPE off src dst .ADDI
  | .ExecuteAs (.JALR (off,src,dst)) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

def restoreOffset (n : Nat) : Nat := 216+2*n
def restorePC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (restoreOffset n)

def restoreRegister (slot : Fin 13) : Register :=
  ([.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] : List Register)[slot.val]

def restoreValue (slot : Fin 13) (value : Address) : RegisterType (restoreRegister slot) :=
  cast (by
    rcases slot with ⟨n, hn⟩
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
        n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;> rfl) value

def restoreBefore (s : RAMMachine) (base : Address) (n : Nat) : RAMMachine :=
  put s .nextPC (restorePC base (n+1))

def restoreWord (s : RAMMachine) (base : Address) (slot : Fin 13) (value : Address) : RAMMachine :=
  put (restoreBefore s base slot.val) (restoreRegister slot) (restoreValue slot value)

def restoreState (s : RAMMachine) (base : Address) (value : Nat → Address) : Nat → RAMMachine
  | 0 => s
  | n+1 => if lt : n < 13 then
      put (restoreWord (restoreState s base value n) base ⟨n,lt⟩ (value n)) .PC (restorePC base (n+1))
    else restoreState s base value n

def restoredStack (s : RAMMachine) (base sp : Address) : RAMMachine :=
  put (put (restoreBefore s base 13) .x2 (sp+128)) .PC (restorePC base 14)

def returnedState (s : RAMMachine) (base target : Address) : RAMMachine :=
  put (put (restoreBefore s base 14) .nextPC target) .PC target

structure RestoreFetch (s : RAMMachine) (base : Address) (n : Nat) : Prop where
  atPC : s.regs.get? .PC = some (restorePC base n)
  even : Sail.BitVec.access (restorePC base n) 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  granules : ∃ mapping, InitialFetchGranules mapping s (restorePC base n)
    (halfword (restoreOffset n)) (halfword (restoreOffset n+2))

structure RestoreEntry (s : RAMMachine) (base sp target : Address) (value : Nat → Address) : Prop where
  spReg : s.regs.get? .x2 = some sp
  targetValue : value 0 = target
  even : Sail.BitVec.access target 0 = 0#1
  fetch : ∀ slot : Fin 13, RestoreFetch (restoreState s base value slot.val) base slot.val
  read : ∀ slot : Fin 13,
    let q := restoreBefore (restoreState s base value slot.val) base slot.val
    (vmem_read (.Regidx 2) (BitVec.ofNat 64 (8*slot.val)) 8 (.Load .Data) false false false).run q =
      .ok (.Ok (value slot.val)) q
  deallocate : RestoreFetch (restoreState s base value 13) base 13
  returnFetch : RestoreFetch (restoredStack (restoreState s base value 13) base sp) base 14
  returnZca : let q := restoreBefore (restoredStack (restoreState s base value 13) base sp) base 14
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  returnLanding : let q := restoreBefore (restoredStack (restoreState s base value 13) base sp) base 14
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q

def RestoreExpected : Prop :=
  ∀ s base sp target value, RestoreEntry s base sp target value →
    let loaded := restoreState s base value 13
    let unstacked := restoredStack loaded base sp
    let t := returnedState unstacked base target
    (∀ slot : Fin 13, (retireFetched executeRestore).run (restoreState s base value slot.val) =
      .ok true (restoreState s base value (slot.val+1))) ∧
    (retireFetched executeRestore).run loaded = .ok true unstacked ∧
    (retireFetched executeRestore).run unstacked = .ok true t ∧
    t.regs.get? .PC = some target ∧ t.regs.get? .x2 = some (sp+128) ∧
    (∀ slot : Fin 13, t.regs.get? (restoreRegister slot) = some (restoreValue slot (value slot.val))) ∧
    t.regs.get? .x10 = s.regs.get? .x10 ∧ t.mem = s.mem

end Quic.DropSpaceRecords.RISCV64
