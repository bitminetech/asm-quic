import Proofs.QuicRecvPNX86CalleeEvents

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

inductive LeafScalar : Instr → Prop where
  | move (dst src : GPR) (n : Nat) : LeafScalar ⟨.mov .q (.reg dst) (.reg src), n⟩
  | load (dst src : GPR) (disp : Word) (n : Nat) :
      LeafScalar ⟨.mov .q (.reg dst) (.mem {base := some src, disp := disp}), n⟩
  | store (dst src : GPR) (disp : Word) (n : Nat) :
      LeafScalar ⟨.mov .q (.mem {base := some dst, disp := disp}) (.reg src), n⟩
  | immediate (dst : GPR) (v : Word) (n : Nat) : LeafScalar ⟨.mov .d (.reg dst) (.imm v), n⟩
  | cmp (dst src : GPR) (n : Nat) : LeafScalar ⟨.bin .cmp .q (.reg dst) (.reg src), n⟩
  | cmpConstant (dst : GPR) (v : Word) (n : Nat) : LeafScalar ⟨.bin .cmp .q (.reg dst) (.imm v), n⟩
  | add (dst src : GPR) (n : Nat) : LeafScalar ⟨.bin .add .q (.reg dst) (.reg src), n⟩
  | xor32 (dst src : GPR) (n : Nat) : LeafScalar ⟨.bin .xor .d (.reg dst) (.reg src), n⟩
  | inc (dst : GPR) (n : Nat) : LeafScalar ⟨.un .inc .q (.reg dst), n⟩
  | dec (dst : GPR) (n : Nat) : LeafScalar ⟨.un .dec .q (.reg dst), n⟩
  | shl (dst : GPR) (n : Nat) : LeafScalar ⟨.shift .shl .q (.reg dst) (.imm8 4), n⟩
  | lea (dst src : GPR) (disp : Word) (n : Nat) :
      LeafScalar ⟨.lea .q dst {base := some src, disp := disp}, n⟩
  | conditional (cc : Cc) (rel : Word) (n : Nat) : LeafScalar ⟨.jcc cc rel, n⟩
  | jump (rel : Word) (n : Nat) : LeafScalar ⟨.jmp (.rel rel), n⟩
  | ret (n : Nat) : LeafScalar ⟨.ret, n⟩

theorem leafNoCall {i : Instr} {s : Cpu} {p : Quic.Put24.Contract.Profile}
    {l : Quic.Put24.Contract.Load p} (ok : LeafScalar i) : callsAt l i s (step i s) = [] := by
  cases ok <;> rfl

theorem leafEffect {i : Instr} {s : Cpu} (live : s.ms = none) (ok : LeafScalar i) :
    (step i s).mem = s.mem ∨
      ∃ p v, (observe i s).write = some (p, 8) ∧ (step i s).mem = s.mem.writeSize .q p v := by
  cases ok
  case store dst src d n =>
    exact Or.inr ⟨s.regs.get dst + d, s.regs.get src, by
      simp [observe, Ea.addr, Ea.offset, Cpu.getReg], by rw [storeReg _ _ _ _ _ live]; rfl⟩
  case move => exact Or.inl (by rw [moveReg _ _ _ _ live]; rfl)
  case load => exact Or.inl (by rw [loadWord _ _ _ _ _ live]; rfl)
  case cmp => exact Or.inl (by rw [cmpReg _ _ _ _ live]; rfl)
  case cmpConstant => exact Or.inl (by rw [cmpImm _ _ _ _ live]; rfl)
  case shl => exact Or.inl (by rw [shiftWord _ _ _ live]; rfl)
  case lea => exact Or.inl (by rw [leaWord _ _ _ _ _ live]; rfl)
  all_goals
    apply Or.inl
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Cpu.popValue, Cpu.setRipChecked]
  all_goals try split
  all_goals try split
  all_goals simp [Cpu.halt, live, Cpu.setRip]

def dataEvent (pc : Address) (len : Nat) (access : Option (Bool × Address)) : Access :=
  match access with
  | none => ⟨pc, pc, len, none, none⟩
  | some (false, a) => ⟨pc, pc, len, some (a, 8), none⟩
  | some (true, a) => ⟨pc, pc, len, none, some (a, 8)⟩

namespace Insert
open Quic.RangeInsert.X86_64

def access (len : Nat) (e : Event) : Quic.RecvPN.Access :=
  dataEvent e.pc len (e.data.map fun a => match a with
    | .read ptr => (false, ptr)
    | .write ptr => (true, ptr))

def traceAccess (base : Address) (e : Event) : Quic.RecvPN.Access :=
  let off := (e.pc - base).toNat
  access ((insertDecode (Linked.insertX86.bytes.drop off)).map Instr.len |>.getD 0) e

theorem scalar {off : Nat} (site : off ∈ Linked.insertX86.starts) {i : Instr}
    (found : insertDecode (Linked.insertX86.bytes.drop off) = some i) (base : Address) (s : Cpu)
    (pc : s.rip = Linked.addr base off) :
    LeafScalar i ∧ Quic.RecvPN.X86_64.observe i s = traceAccess base (Quic.RangeInsert.X86_64.observe base s off) := by
  have bound : off < 2^64 := Nat.lt_of_lt_of_le (insertBelow site) (by decide)
  have pos : (Linked.addr base off - base).toNat = off := relativeAt base bound
  have eventPC : (Quic.RangeInsert.X86_64.observe base s off).pc = Linked.addr base off := rfl
  unfold traceAccess
  rw [eventPC, pos]
  dsimp only
  rw [found]
  change LeafScalar i ∧ Quic.RecvPN.X86_64.observe i s = access i.len (Quic.RangeInsert.X86_64.observe base s off)
  simp only [Linked.insertX86, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases found <;> constructor
  all_goals first | constructor | simp [ Quic.RecvPN.X86_64.observe, access, dataEvent,
      Quic.RangeInsert.X86_64.observe, event, pc, Ea.addr, Ea.offset, Regs.get, Cpu.getReg,
      Quic.RangeInsert.X86_64.addr, Linked.addr]

end Insert

namespace Remove
open Quic.RangeRemove.X86_64

def access (len : Nat) (e : Event) : Quic.RecvPN.Access :=
  dataEvent e.pc len (e.data.map fun a => match a with
    | .read ptr => (false, ptr)
    | .write ptr => (true, ptr))

def traceAccess (base : Address) (e : Event) : Quic.RecvPN.Access :=
  let off := (e.pc - base).toNat
  access ((removeDecode (Linked.removeX86.bytes.drop off)).map Instr.len |>.getD 0) e

theorem scalar {off : Nat} (site : off ∈ Linked.removeX86.starts) {i : Instr}
    (found : removeDecode (Linked.removeX86.bytes.drop off) = some i) (base : Address) (s : Cpu)
    (pc : s.rip = Linked.addr base off) :
    LeafScalar i ∧ Quic.RecvPN.X86_64.observe i s = traceAccess base (Quic.RangeRemove.X86_64.observe base s off) := by
  have bound : off < 2^64 := Nat.lt_of_lt_of_le (removeBelow site) (by decide)
  have pos : (Linked.addr base off - base).toNat = off := relativeAt base bound
  have eventPC : (Quic.RangeRemove.X86_64.observe base s off).pc = Linked.addr base off := rfl
  unfold traceAccess
  rw [eventPC, pos]
  dsimp only
  rw [found]
  change LeafScalar i ∧ Quic.RecvPN.X86_64.observe i s = access i.len (Quic.RangeRemove.X86_64.observe base s off)
  simp only [Linked.removeX86, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases found <;> constructor
  all_goals first | constructor | simp [ Quic.RecvPN.X86_64.observe, access, dataEvent,
      Quic.RangeRemove.X86_64.observe, event, pc, Ea.addr, Ea.offset, Regs.get, Cpu.getReg,
      Quic.RangeRemove.X86_64.addr, Linked.addr, BitVec.sub_eq_add_neg]

end Remove

end Quic.RecvPN.X86_64
