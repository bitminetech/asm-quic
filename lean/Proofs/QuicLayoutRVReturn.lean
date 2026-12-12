import Proofs.QuicLayoutRVStore

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem mappedNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2^n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem mappedWord (c : Context) (base : Address) (i : Nat) :
    readWord (byteAt c base) i = (mappedBytes c.mapping (base + BitVec.ofNat 64 i) 8).toNat := by
  rw [readWord, EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList]
  simp only [mappedBytes, mappedNat, BitVec.add_zero, Nat.reducePow]
  simp only [Vector.ofFn, Array.toList_ofFn]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_zero, Fin.val_succ, byteAt, UInt8.toNat, BitVec.ofNat_add,
    BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
  omega

theorem mappedWord_eq (c : Context) (base : Address) (i : Nat) :
    mappedBytes c.mapping (base + BitVec.ofNat 64 i) 8 =
      BitVec.ofNat 64 (readWord (byteAt c base) i) := by
  rw [mappedWord, BitVec.ofNat_toNat]
  exact (BitVec.setWidth_eq _).symm

theorem memory_writeAt (c : Context) (s : RAMMachine) (next : Nat) (dst : Arg) (word : Address) :
    (writeAt c s next dst word).mem = s.mem := writeArgMemory _ _ _

theorem memory_branchAt (c : Context) (s : RAMMachine) (fall target : Nat) (taken : Bool) :
    (branchAt c s fall target taken).mem = s.mem := by cases taken <;> rfl

def returnAt (c : Context) (s : RAMMachine) (next : Nat) :=
  put (put (staged c s next) .nextPC c.continuation) .PC c.continuation

theorem returnMemory (c : Context) (s : RAMMachine) (next : Nat) :
    (returnAt c s next).mem = s.mem := rfl

theorem returnRegister (c : Context) (s : RAMMachine) (next : Nat) (src : Arg) :
    src.read (returnAt c s next) = src.read s := by
  simp only [returnAt, staged, readArg_atPC, readArg_atNext]

theorem returnFrame {c : Context} {s : RAMMachine} {off : Nat} (start : AtSite c s off)
    (next : Nat) : ProtectedFrame c.footprint c.entry (returnAt c s next) :=
  frame_trans (stageFrame start next)
    (frame_trans (frame_put _ _ .nextPC _ (by simp [ScratchRegister]))
      (frame_put _ _ .PC _ (by simp [ScratchRegister])))

theorem retireReturn {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} {row : InstructionSite} (listed : row ∈ instructionSites)
    (start : AtSite entry.context s row.offset) (returns : isReturn row.instruction = true)
    (exec : expand row.instruction = .JALR (0, r 1, r 0)) :
    Fetched s [observe s row.encoding.width row.instruction]
      (returnAt entry.context s (row.offset + row.encoding.width)) := by
  let c := entry.context
  let next := row.offset + row.encoding.width
  let st := staged c s next
  have frame := stageFrame start next
  have link : st.regs.get? .x1 = some c.continuation :=
    (frame.1 .x1 (by simp [ScratchRegister])).symm.trans h.linkReg
  have native := run_link_return st c.continuation (addressAt c next)
    link (read_put _ _ _) h.targetAligned (zca_of_frame frame h.misa)
    (landing_disabled_of_frame frame h.misa h.supervisor h.machine h.privilege)
  have retired := retire_decoded (s := s) (after := put st .nextPC c.continuation)
    executeSite row.encoding.width row.instruction (addressAt c row.offset)
    c.continuation start.pc (by rw [addressAt_add, executeSite, exec]; exact native)
    (read_put _ _ _)
  exact .ret (fetchSite h listed start.frame start.pc) returns retired

theorem observeReg (s : RAMMachine) (src : Arg) (v : Address) (read : src.read s = some v) :
    reg s src.index = v := by
  rw [reg, readArg _ _ _ read]

def fetchEvents (pc : Address) (width : Nat) : List Event :=
  if pc.toNat % 4 = 0 then [⟨Access.fetch, pc, 4⟩]
  else [⟨Access.fetch, pc, 2⟩] ++
    (if width = 4 then [⟨Access.fetch, pc + 2, 2⟩] else [])

def certifiedObservation (c : Context) (row : InstructionSite) (reads writes : List Event) :
    Observation :=
  let pc := addressAt c row.offset
  ⟨pc, fetchEvents pc row.encoding.width, reads, writes⟩

theorem observeSilent {c : Context} {s : RAMMachine} {row : InstructionSite}
    (ready : AtSite c s row.offset)
    (quiet : (match expand row.instruction with
      | .LOAD _ | .STORE _ => false
      | _ => true) = true) :
    observe s row.encoding.width row.instruction = certifiedObservation c row [] [] := by
  unfold observe certifiedObservation fetchEvents
  rw [ready.pc]
  split at quiet <;> simp_all

theorem observeLoad {c : Context} {s : RAMMachine} {row : InstructionSite}
    (ready : AtSite c s row.offset) (src : Arg) (ptr : Address)
    (read : src.read s = some ptr) (imm : BitVec 12) (dst : Arg)
    (load : expand row.instruction = .LOAD (imm, src.index, dst.index, false, 8)) :
    observe s row.encoding.width row.instruction =
      certifiedObservation c row [⟨.read, ptr + imm.signExtend 64, 8⟩] [] := by
  unfold observe certifiedObservation fetchEvents
  rw [ready.pc, load]
  dsimp only
  rw [observeReg _ _ _ read]
  rfl

theorem observeStore {c : Context} {s : RAMMachine} {row : InstructionSite}
    (ready : AtSite c s row.offset) (base : Arg) (ptr : Address)
    (read : base.read s = some ptr) (imm : BitVec 12) (src : Arg)
    (store : expand row.instruction = .STORE (imm, src.index, base.index, 8)) :
    observe s row.encoding.width row.instruction =
      certifiedObservation c row [] [⟨.write, ptr + imm.signExtend 64, 8⟩] := by
  unfold observe certifiedObservation fetchEvents
  rw [ready.pc, store]
  dsimp only
  rw [observeReg _ _ _ read]
  rfl

end Quic.Layout.RISCV64
