import Expected.QuicDatagramARM64Publication

namespace Quic.Datagram.ARM64

open Arm64

/-- Four publication words at quic_datagram + 0x250 in the Linux ARM64
linked sender image for ddf0f2b4.
The words also match the three assembled ARM64 object profiles. -/
def words : List (BitVec 32) := [0xa900354c, 0xf900094e, 0x9100056b, 0xf900092b]

def classificationWords : List (BitVec 32) := [0xf940174f, 0x927f01ef, 0xd27f01ef, 0xaa0f09ce]

def program (base : Word) : Program := Program.ofWords base words

def Image (words : List (BitVec 32)) (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = words[i.val]

def HasImage := Image words

def flagsLoad : Instr := .ldr .W64 .X64 false (.gpr 15) (.Offset (.gpr 26) 40)
def elicitMask : Instr := .logicalImm .W64 .AND (.gpr 15) (.gpr 15) 2
def elicitInvert : Instr := .logicalImm .W64 .EOR (.gpr 15) (.gpr 15) 2
def infoCombine : Instr := .logicalShift .W64 .ORR (.gpr 14) (.gpr 14) (.gpr 15) .LSL 2

def pairStore : Instr := .stp .W64 (.gpr 12) (.gpr 13) (.Offset (.gpr 10) 0)
def infoStore : Instr := .str .X64 (.gpr 14) (.Offset (.gpr 10) 16)
def countAdd : Instr := .addSubImm .W64 .ADD (.gpr 11) (.gpr 11) 1 false
def countStore : Instr := .str .X64 (.gpr 11) (.Offset (.gpr 9) 16)

theorem decode_words :
    decode words[0]! = some pairStore ∧ decode words[1]! = some infoStore ∧
    decode words[2]! = some countAdd ∧ decode words[3]! = some countStore := by
  decide +kernel

theorem fetched_step (words : List (BitVec 32)) (base : Word) (state : State) (i : Fin words.length)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * i.val))
    (image : Image words base state.mem) (running : state.status = .Running)
    (instr : Instr) (decoded : decode words[i.val] = some instr) :
    Step (Program.ofWords base words) state ((Program.ofWords base words).evalInst instr state) := by
  apply Step.exec running
  rw [pc]
  obtain ⟨aligned, executable, word⟩ := image i
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decoded]
  rfl

end Quic.Datagram.ARM64
