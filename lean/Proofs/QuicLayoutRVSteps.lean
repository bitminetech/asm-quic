import Proofs.QuicLayoutRVReturn

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev SiteIndex := Fin 87

theorem instructionCount : instructionSites.length = 87 := rfl

def site (i : SiteIndex) : InstructionSite :=
  instructionSites[i.val]'(instructionCount.symm ▸ i.isLt)

theorem siteListed (i : SiteIndex) : site i ∈ instructionSites :=
  List.getElem_mem _

theorem relativeAddress (c : Context) (origin target : Nat) (off : BitVec 13)
    (displacement : BitVec.ofNat 64 origin + off.signExtend 64 = BitVec.ofNat 64 target) :
    addressAt c origin + off.signExtend 64 = addressAt c target := by
  rw [addressAt, BitVec.add_assoc, displacement]
  rfl

theorem entrySite {entry : State} {load : Load .linuxRV} (h : Entry load entry) :
    AtSite entry.context entry.machine 0 := by
  rw [h.initial]
  exact ⟨frame_refl _ _, by simpa [addressAt] using h.pc⟩

theorem retireLoad {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} (row : InstructionSite) (listed : row ∈ instructionSites)
    (start : AtSite entry.context s row.offset) (ordinary : isReturn row.instruction = false)
    (src dst : Arg) (ptr : Address) (read : src.read s = some ptr)
    (imm : BitVec 12) (offset : Nat)
    (offsetEq : imm.signExtend 64 = BitVec.ofNat 64 offset)
    (alignment : (ptr + BitVec.ofNat 64 offset).toNat % 8 = 0)
    (grant : let address := ptr + BitVec.ofNat 64 offset
      entry.context.scope address 8 (.Load .Data) ∧
      OrdinaryRead entry.context.mapping entry.context.entry address 8 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr address) (.Load .Data)).run entry.context.entry =
        .ok (.Virtaddr address) entry.context.entry)
    (exec : expand row.instruction = .LOAD (imm, src.index, dst.index, false, 8)) :
    BeforeReturn s
      [certifiedObservation entry.context row [⟨.read, ptr + BitVec.ofNat 64 offset, 8⟩] []]
      (writeAt entry.context s (row.offset + row.encoding.width) dst
        (BitVec.ofNat 64 (readWord (byteAt entry.context ptr) offset))) := by
  let c := entry.context
  let next := row.offset + row.encoding.width
  let st := staged c s next
  let v := BitVec.ofNat 64 (readWord (byteAt c ptr) offset)
  have readSt : src.read st = some ptr := (readArg_atNext _ _ _).trans read
  have native := wordRead h (stageFrame start next) src dst ptr readSt imm offset offsetEq alignment grant
  have path := retireWrite h listed start ordinary dst v
    (by rw [executeSite, exec]; simpa only [mappedWord_eq] using native)
  rw [observeLoad start src ptr read imm dst exec, offsetEq] at path
  exact path

theorem retireSilent {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} (row : InstructionSite) (listed : row ∈ instructionSites)
    (start : AtSite entry.context s row.offset) (ordinary : isReturn row.instruction = false)
    (quiet : (match expand row.instruction with | .LOAD _ | .STORE _ => false | _ => true) = true)
    (dst : Arg) (word : Address)
    (exec : (executeSite row.instruction).run (staged entry.context s (row.offset + row.encoding.width)) =
      .ok (.Retire_Success ()) (dst.write (staged entry.context s (row.offset + row.encoding.width)) word)) :
    BeforeReturn s [certifiedObservation entry.context row [] []]
      (writeAt entry.context s (row.offset + row.encoding.width) dst word) := by
  simpa only [observeSilent start quiet] using retireWrite h listed start ordinary dst word exec

theorem retireSilentBranch {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} (row : InstructionSite) (listed : row ∈ instructionSites)
    (start : AtSite entry.context s row.offset) (ordinary : isReturn row.instruction = false)
    (target : Nat) (targetIn : target ∈ offsets) (imm : BitVec 13)
    (jump : BitVec.ofNat 64 row.offset + imm.signExtend 64 = BitVec.ofNat 64 target)
    (src rhs : Arg) (kind : Test) (a b : Address)
    (first : src.read s = some a) (second : rhs.read s = some b)
    (exec : expand row.instruction = .BTYPE (imm, rhs.index, src.index, kind.op)) :
    BeforeReturn s [certifiedObservation entry.context row [] []]
      (branchAt entry.context s (row.offset + row.encoding.width) target (kind.taken a b)) := by
  have quiet : (match expand row.instruction with | .LOAD _ | .STORE _ => false | _ => true) = true := by
    rw [exec]
  simpa only [observeSilent start quiet] using
    retireBranch h listed start ordinary target targetIn imm (relativeAddress _ _ _ _ jump)
      src rhs kind a b first second exec

theorem retireSilentReturn {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} (row : InstructionSite) (listed : row ∈ instructionSites)
    (start : AtSite entry.context s row.offset) (returns : isReturn row.instruction = true)
    (exec : expand row.instruction = .JALR (0, r 1, r 0)) :
    Fetched s [certifiedObservation entry.context row [] []]
      (returnAt entry.context s (row.offset + row.encoding.width)) := by
  have quiet : (match expand row.instruction with | .LOAD _ | .STORE _ => false | _ => true) = true := by
    rw [exec]
  simpa only [observeSilent start quiet] using retireReturn h listed start returns exec

theorem retireObservedStore {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} (row : InstructionSite) (listed : row ∈ instructionSites)
    (start : AtSite entry.context s row.offset) (ordinary : isReturn row.instruction = false)
    (src base : Arg) (word : Address) (value : src.read s = some word)
    (ptr : base.read s = some entry.context.outputPtr)
    (field : Nat) (fieldIn : field ∈ ([0, 8, 16, 24] : List Nat))
    (room : resultSize ≤ (key entry.context).outputExtent)
    (imm : BitVec 12) (immWord : imm.signExtend 64 = BitVec.ofNat 64 field)
    (exec : expand row.instruction = .STORE (imm, src.index, base.index, 8)) :
    BeforeReturn s
      [certifiedObservation entry.context row []
        [⟨.write, entry.context.outputPtr + BitVec.ofNat 64 field, 8⟩]]
      (storeAt entry.context s (row.offset + row.encoding.width) field word) := by
  simpa only [observeStore start base _ ptr imm src exec, immWord] using
    retireStore h listed start ordinary src base word value ptr field fieldIn room imm immWord exec

end Quic.Layout.RISCV64
