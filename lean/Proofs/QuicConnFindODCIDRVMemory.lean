import Proofs.QuicConnFindODCIDRVFetch

noncomputable section
namespace Quic.ConnFindODCID.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {x : Invocation} {e : Entry l x} {s t : RAMMachine} {off : Nat}
private theorem appendNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (BitVec.append a b).toNat = a.toNat * 2^n + b.toNat := by
  change (a ++ b).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem wordRead (m : LinuxMapping) (a : Word) : reader.word m a = mappedBytes m a 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [sizeWord]
  unfold Read.number
  rw [ofLEList]
  simp only [Read.bytes, reader, mappedBytes,BitVec.add_assoc,BitVec.reduceAdd, appendNat, BitVec.add_zero,
    Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_succ, Fin.val_zero, UInt8.toNat_ofBitVec, Nat.reduceAdd]
  change _ = (BitVec.append (BitVec.append (BitVec.append (BitVec.append (BitVec.append (BitVec.append (BitVec.append (m.byteAt (a + 7#64)) (m.byteAt (a + 6#64))) (m.byteAt (a + 5#64))) (m.byteAt (a + 4#64))) (m.byteAt (a + 3#64))) (m.byteAt (a + 2#64))) (m.byteAt (a + 1#64))) (m.byteAt a)).toNat
  rw [appendNat (m := 56) (n := 8), appendNat (m := 48) (n := 8), appendNat (m := 40) (n := 8), appendNat (m := 32) (n := 8), appendNat (m := 24) (n := 8), appendNat (m := 16) (n := 8), appendNat (m := 8) (n := 8)]
  omega

theorem dwordRead (m : LinuxMapping) (a : Word) :
    BitVec.ofNat 32 (reader.number m a 4) = mappedBytes m a 4 := by
  apply BitVec.eq_of_toNat_eq
  have h : reader.number m a 4 < 2 ^ 32 := ofLEBound (reader.bytes m a 4)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  unfold Read.number
  rw [ofLEList]
  simp only [Read.bytes, reader, mappedBytes,BitVec.add_assoc,BitVec.reduceAdd, appendNat, BitVec.add_zero,
    Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_succ, Fin.val_zero, UInt8.toNat_ofBitVec, Nat.reduceAdd]
  change _ = (BitVec.append (BitVec.append (BitVec.append (m.byteAt (a + 3#64)) (m.byteAt (a + 2#64))) (m.byteAt (a + 1#64))) (m.byteAt a)).toNat
  rw [appendNat (m := 24) (n := 8), appendNat (m := 16) (n := 8), appendNat (m := 8) (n := 8)]
  omega


structure Grant {l : Load .linuxRV} {x : Invocation} (e : Entry l x) (p : Word) (w : Nat) : Prop where
  scope : e.accessScope p w (.Load .Data)
  ram : OrdinaryRead x.mapping x.cpu p w (.Load .Data)
  unm : (transform_effective_address (.Virtaddr p) (.Load .Data)).run x.cpu = .ok (.Virtaddr p) x.cpu
  align : p.toNat % w = 0

theorem grant (e : Entry l x) (reg : Quic.Baseline.Region)
    (mem : reg ∈ x.buffers.inputRegions x.extents) (j w : Nat) (sz : w = 4 ∨ w = 8)
    (mul : j % w = 0) (fit : j+w ≤ reg.size) :
    Grant e (reg.base + BitVec.ofNat 64 j) w := by
  obtain ⟨scope,_,ram,unm⟩ := e.readable reg mem j w sz mul fit
  refine ⟨scope,ram,unm,?_⟩
  have al := e.layout.aligned reg (List.mem_cons_of_mem _ mem)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases sz with rfl | rfl <;> omega

theorem grantSlot (e : Entry l x) {i : Nat} (lt : i < reader.count x.mapping x.buffers)
    (j w : Nat) (sz : w = 4 ∨ w = 8) (mul : j % w = 0) (fit : j+w ≤ ConnAt.stride) :
    Grant e (slotAddress x.buffers ConnAt.tableOffset i + BitVec.ofNat 64 j) w := by
  rw [slotAdd]
  apply grant e ⟨x.buffers.node,x.extents.node⟩ (by simp [Buffers.inputRegions]) _ _ sz
  · unfold ConnAt.slotOffset ConnAt.tableOffset ConnAt.stride
    rcases sz with rfl | rfl <;> omega
  · exact slotFits _ _ _ _ e.layout i j w lt fit

theorem stageFrame (h : Ready e off s) :
    ProtectedFrame e.footprint x.cpu (stage l s off) :=
  frame_trans h.frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

def advance (l : Load .linuxRV) (s : RAMMachine) (off : Nat) (d : Register) (v : RegisterType d) :=
  put (put (stage l s off) d v) .PC (site l (off+4))

theorem regStep {op : instruction} {data : List Event}
    (h : Ready e off s) (bound : off < (image .linuxRV).length)
    (decode : fetchOpcode.run s = .ok (some op) s)
    (events : observe s op = data) (d : Register) (v : RegisterType d)
    (scratch : ScratchRegister d) (diff : Register.nextPC ≠ d)
    (effect : (executeSite op).run (stage l s off) = .ok (.Retire_Success ()) (put (stage l s off) d v)) :
    Prefix (l.actualCall+4) s (emit l.actualEntry [(off,4)] data) (advance l s off d v) ∧
      Ready e (off+4) (advance l s off d v) := by
  exact ⟨one h bound decode events effect ((read_put_other _ _ _ _ diff).trans (read_put _ _ _)),
    frame_trans (stageFrame h) (frame_trans (frame_put _ _ _ _ scratch)
      (frame_put _ _ _ _ (by simp [ScratchRegister]))),read_put _ _ _⟩

theorem read1 {v : Word} (atReg : s.regs.get? .x1 = some v) :
    (rX_bits (r 1)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 v atReg]

theorem read5 {v : Word} (atReg : s.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 v atReg]

theorem read6 {v : Word} (atReg : s.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 v atReg]

theorem read7 {v : Word} (atReg : s.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 v atReg]

theorem read10 {v : Word} (atReg : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v atReg]

theorem read11 {v : Word} (atReg : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v atReg]

theorem read12 {v : Word} (atReg : s.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v atReg]

theorem read13 {v : Word} (atReg : s.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v atReg]

theorem read14 {v : Word} (atReg : s.regs.get? .x14 = some v) :
    (rX_bits (r 14)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 v atReg]

theorem read15 {v : Word} (atReg : s.regs.get? .x15 = some v) :
    (rX_bits (r 15)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 v atReg]

theorem read16 {v : Word} (atReg : s.regs.get? .x16 = some v) :
    (rX_bits (r 16)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 v atReg]

theorem read17 {v : Word} (atReg : s.regs.get? .x17 = some v) :
    (rX_bits (r 17)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 v atReg]

theorem load4 {src dst : regidx} {base addr : Word} {imm : BitVec 12}
    (h : Ready e off s) (source : (rX_bits src).run (stage l s off) = .ok base (stage l s off))
    (addressAt : base + sign_extend (m := 64) imm = addr) (g : Grant e addr 4)
    (write : (wX_bits dst ((BitVec.ofNat 32 (reader.number x.mapping addr 4)).zeroExtend 64)).run (stage l s off) = .ok () t) :
    (execute_LOAD imm src dst true 4).run (stage l s off) = .ok (.Retire_Success ()) t := by
  subst addr
  obtain ⟨status, atStatus, mprv⟩ := e.mstatus
  obtain ⟨mode, entryMode⟩ := e.mode
  have frame := stageFrame h
  have ram := e.platform.transport _ _ _ _ _ frame.1 frame.2 g.scope g.ram
  have unm := e.platform.transformLoad _ _ _ frame.1 g.unm
  have read := registerWidth4Read src source unm status mode
    ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus) mprv
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege)
    (e.platform.userMode _ _ _ frame.1 entryMode) ram g.align
  rw [dwordRead] at write
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run (stage l s off) = .ok () (stage l s off) := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits dst ((mappedBytes x.mapping _ 4).zeroExtend 64) >>= fun _ => pure RETIRE_SUCCESS).run (stage l s off) = _
  simp only [run_bind,write,run_pure,RETIRE_SUCCESS]

theorem load8 {src dst : regidx} {base addr : Word} {imm : BitVec 12}
    (h : Ready e off s) (source : (rX_bits src).run (stage l s off) = .ok base (stage l s off))
    (addressAt : base + sign_extend (m := 64) imm = addr) (g : Grant e addr 8)
    (write : (wX_bits dst (reader.word x.mapping addr)).run (stage l s off) = .ok () t) :
    (execute_LOAD imm src dst false 8).run (stage l s off) = .ok (.Retire_Success ()) t := by
  subst addr
  obtain ⟨status, atStatus, mprv⟩ := e.mstatus
  obtain ⟨mode, entryMode⟩ := e.mode
  have frame := stageFrame h
  have ram := e.platform.transport _ _ _ _ _ frame.1 frame.2 g.scope g.ram
  have unm := e.platform.transformLoad _ _ _ frame.1 g.unm
  have read := registerWordRead src source unm status mode
    ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus) mprv
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege)
    (e.platform.userMode _ _ _ frame.1 entryMode) ram g.align
  rw [wordRead] at write
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run (stage l s off) = .ok () (stage l s off) := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits dst (extend_value false (mappedBytes x.mapping _ 8)) >>= fun _ => pure RETIRE_SUCCESS).run (stage l s off) = _
  have ext (v : BitVec 64) : extend_value (k_n := 64) false v = v := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend, zero_extend, Sail.BitVec.zeroExtend]
  rw [ext]
  simp only [run_bind,write,run_pure,RETIRE_SUCCESS]


end Quic.ConnFindODCID.RISCV64
