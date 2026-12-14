import Expected.QuicIdleResetRISCV64Entry
import Proofs.QuicIdleResetRISCV64Fetch
import Proofs.RISCV64WordRAM

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem frameInitial (c : Invocation) : Frame c c.initial :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem frameReg {c : Invocation} {s : RAMMachine} (h : Frame c s)
    (reg : Register) (v : RegisterType reg) (changed : ¬preserved reg) :
    Frame c (put s reg v) := by
  refine ⟨?_, h.2⟩
  intro q kept
  have ne : q ≠ reg := fun eq => changed (eq ▸ kept)
  exact (read_put_other _ _ _ _ ne).trans (h.1 q kept)

theorem wordRegs (s : RAMMachine) (addr v : Word) : (patchWord s addr v).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing s with
  | nil => rfl
  | cons i tail step => exact step _

theorem frameWord {c : Invocation} {s : RAMMachine} (e : Entry c)
    (h : Frame c s) (a value : Word) (allowed : a ∈ writeLocations c) :
    Frame c (patchWord s (c.physical a) value) := by
  refine ⟨fun reg kept => ?_, ?_, ?_⟩
  · exact (congrArg (fun rs => rs.get? reg) (wordRegs s _ _)).trans (h.1 reg kept)
  · intro i outside
    exact (patchWord_outside s _ value i (fun j hj eq => outside ⟨a, allowed, j, hj, eq.symm⟩)).trans
      (h.2.1 i outside)
  · intro i prot
    exact (patchWord_outside s _ value i (fun j hj eq => e.writableUnprotected a allowed j hj (eq ▸ prot))).trans
      (h.2.2 i prot)

theorem addressAdd (base : Word) (i n : Nat) :
    address base i + BitVec.ofNat 64 n = address base (i + n) := by
  unfold address
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem codeEven (c : Invocation) (e : Entry c) (i : Nat) :
    Sail.BitVec.access (address c.base (4 * i)) 0 = 0#1 := by
  have align := e.codeAlign
  apply halfword_aligned_of_toNat
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem slotAlign (c : Invocation) (e : Entry c) (n : Nat) :
    (slot c n).toNat % 8 = 0 := by
  have low := e.stackLow
  have align := e.stackAlign
  have hf : (frameBase c).toNat = c.stack.toNat - 64 :=
    BitVec.toNat_sub_of_le (x := c.stack) (y := 64#64) low
  simp only [slot, address, BitVec.toNat_add, BitVec.toNat_ofNat, hf]
  omega

theorem localSlot (c : Invocation) (n : Nat) (h : n < 7) : slot c n ∈ writeLocations c := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨n,List.mem_range.mpr h,rfl⟩

theorem inputUnchanged {c : Invocation} {s : RAMMachine} (e : Entry c) (f : Frame c s)
    {a : Word} (ha : a ∈ inputsLocations c) : WordUnchanged c s a :=
  fun j hj => f.2.1 _ (e.inputSeparation a ha j hj)

theorem join {s q t : RAMMachine} {a b : List Quic.PTOPeriodUncapped.Event}
    (head : Fetched s a q) (tail : Fetched q b t) : Fetched s (a ++ b) t := by
  induction head with
  | done => exact tail
  | next decoded obs step _ ih => exact .next decoded obs step (ih tail)

theorem registerWordWrite {s : RAMMachine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + offset = address) (word : Address) :
    (vmem_write baseReg offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at pointer unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem run_store_word {s : RAMMachine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg baseReg 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := registerWordWrite ram aligned baseReg pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

theorem add_immediate {s t : RAMMachine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (read : (rX_bits src).run s = .ok value s)
    (written : (wX_bits dst (value + imm.signExtend 64)).run s = .ok () t) :
    (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_ITYPE, run_bind, run_pure, read]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, written]
  rfl

private def firstStage (c : Invocation) : RAMMachine :=
  put c.initial .nextPC (address c.base 4)

private def firstResult (c : Invocation) : RAMMachine :=
  put (put (firstStage c) .x2 (frameBase c)) .PC (address c.base 4)

private theorem prologue (c : Invocation) (e : Entry c) :
    Fetched c.initial [(c.base,none,none)] (firstResult c) ∧ Frame c (firstResult c) := by
  let staged := firstStage c
  let after := put staged .x2 (frameBase c)
  have pc : c.initial.regs.get? .PC = some (address c.base (4 * 0)) := by
    simpa only [address, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] using e.pc
  have features := e.cpu c.initial (frameInitial c)
  have grant := e.fetch c.initial (frameInitial c) 0 _ (by rfl :
    words[0]? = some (0xfc010113, .ITYPE (-64, r 2, r 2, .ADDI)))
  have obs : observe c.initial (.ITYPE (-64, r 2, r 2, .ADDI)) = some (c.base,none,none) := by
    simp [observe, e.pc]
  have sp : staged.regs.get? .x2 = some c.stack :=
    (read_put_other _ _ _ _ (by decide)).trans e.stack
  have read : (rX_bits (r 2)).run staged = .ok c.stack staged := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read staged .x2 c.stack sp
  have effect : (execute (.ITYPE (-64, r 2, r 2, .ADDI))).run staged = .ok (.Retire_Success ()) after := by
    change (execute_ITYPE (-64) (r 2) (r 2) .ADDI).run staged = .ok (.Retire_Success ()) after
    refine add_immediate (-64) (r 2) (r 2) c.stack read ?_
    change EStateM.Result.ok () (put staged .x2 (c.stack + (-64 : Word))) = EStateM.Result.ok () after
    have eq : c.stack + (-64 : Word) = frameBase c := by unfold frameBase; bv_omega
    rw [eq]
  have next : after.regs.get? .nextPC = some (address c.base 4) :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x2)).trans (read_put _ _ _)
  have run := fetched_word c.mapping c.initial after c.base 0
    (0xfc010113, .ITYPE (-64, r 2, r 2, .ADDI)) (address c.base 4) (c.base,none,none)
    rfl pc (codeEven c e 0) grant features.1 features.2 obs effect next
  exact ⟨run, frameReg (frameReg (frameReg (frameInitial c) .nextPC _ (by simp [preserved, ScratchRegister])) .x2 _ (by simp [preserved, ScratchRegister])) .PC _ (by simp [preserved, ScratchRegister])⟩

private def storeSource (i : Nat) : BitVec 5 := ([1,10,11,12] : List (BitVec 5))[i]!

private def savedStep (c : Invocation) (i : Nat) (value : Word) (s : RAMMachine) : RAMMachine :=
  put (patchWord (put s .nextPC (address c.base (4 * (i+1)+4))) (c.physical (slot c i)) value)
    .PC (address c.base (4 * (i+1)+4))

private theorem saveSlot (c : Invocation) (e : Entry c) (i : Nat) (bound : i < 4)
    (s : RAMMachine) (value : Word) (frame : Frame c s) (pc : s.regs.get? .PC = some (address c.base (4 * (i+1))))
    (sp : s.regs.get? .x2 = some (frameBase c))
    (read : (rX_bits (r (storeSource i))).run (put s .nextPC (address c.base (4 * (i+1)+4))) =
        .ok value (put s .nextPC (address c.base (4 * (i+1)+4)))) :
    Fetched s [(address c.base (4 * (i+1)), none, some (slot c i,8))] (savedStep c i value s) ∧
      Frame c (savedStep c i value s) := by
  let z := put s .nextPC (address c.base (4 * (i+1)+4))
  let after := patchWord z (c.physical (slot c i)) value
  let ins := instruction.STORE (BitVec.ofNat 12 (8 * i), r (storeSource i), r 2, 8)
  have decodeSite : ∃ w, words[i+1]? = some (w,ins) := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  obtain ⟨word,hword⟩ := decodeSite
  have loc : slot c i ∈ writeLocations c := localSlot c i (by omega)
  have frameZ : Frame c z := frameReg frame .nextPC _ (by simp [preserved, ScratchRegister])
  have frameAfter : Frame c after := frameWord e frameZ _ _ loc
  have feats := e.cpu s frame
  have spZ : z.regs.get? .x2 = some (frameBase c) :=
    (read_put_other _ _ _ _ (by decide)).trans sp
  have pointer : (rX_bits (r 2)).run z = .ok (frameBase c) z := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z .x2 (frameBase c) spZ
  have offset : (BitVec.ofNat 12 (8 * i)).signExtend 64 = BitVec.ofNat 64 (8 * i) := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> rfl
  have addressAt : frameBase c + sign_extend (m := 64) (BitVec.ofNat 12 (8 * i)) = slot c i := by
    rw [show sign_extend (m := 64) (BitVec.ofNat 12 (8 * i)) = (BitVec.ofNat 12 (8 * i)).signExtend 64 from rfl, offset]
    rfl
  have effect : (execute ins).run z = .ok (.Retire_Success ()) after :=
    run_store_word (r (storeSource i)) (BitVec.ofNat 12 (8 * i)) (e.store z frameZ _ loc) (slotAlign c e i)
      (r 2) pointer addressAt read
  have pointerS : (rX_bits (r 2)).run s = .ok (frameBase c) s := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x2 (frameBase c) sp
  have obs : observe s ins = some (address c.base (4 * (i+1)), none, some (slot c i,8)) := by
    have same : (rX_bits (r 2#5)).run s = .ok (frameBase c) s := pointerS
    simp [observe, ins, pc, regAddress, same, offset, slot, address]
  have next : after.regs.get? .nextPC = some (address c.base (4 * (i+1)+4)) := by
    rw [show after.regs = z.regs from wordRegs z _ _]
    exact read_put _ _ _
  exact ⟨fetched_word c.mapping s after c.base (i+1) (word,ins) _ _ hword pc
    (codeEven c e _) (e.fetch s frame _ _ hword) feats.1 feats.2 obs effect next,
    frameReg frameAfter .PC _ (by simp [preserved, ScratchRegister])⟩

theorem enter_equal : EnterExpected := by
  intro c e
  obtain ⟨run0,f0⟩ := prologue c e
  let s0 := firstResult c
  have pc0 : s0.regs.get? .PC = some (address c.base 4) := read_put _ _ _
  have stack0 : s0.regs.get? .x2 = some (frameBase c) := by
    simp (disch := decide) only [s0, firstResult, read_put_other, read_put]
  let z0 := put s0 .nextPC (address c.base 8)
  have data0 : z0.regs.get? .x1 = some c.returnPC := by
    simp (disch := decide) only [z0, s0, firstResult, firstStage,
      read_put_other, e.returnPC]
  have read0 : (rX_bits (r (storeSource 0))).run z0 = .ok c.returnPC z0 := by
    simpa [storeSource, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z0 .x1 c.returnPC data0
  obtain ⟨run1, f1⟩ := saveSlot c e 0 (by decide) s0 c.returnPC f0 pc0 stack0 read0
  let s1 := savedStep c 0 c.returnPC s0
  have pc1 : s1.regs.get? .PC = some (address c.base 8) := read_put _ _ _
  have stack1 : s1.regs.get? .x2 = some (frameBase c) := by
    simp (disch := decide) only [s1, savedStep, wordRegs, read_put_other, stack0]
  let z1 := put s1 .nextPC (address c.base 12)
  have data1 : z1.regs.get? .x10 = some c.conn := by
    simp (disch := decide) only [z1, s1, s0, savedStep, firstResult, firstStage,
      wordRegs, read_put_other, e.conn]
  have read1 : (rX_bits (r (storeSource 1))).run z1 = .ok c.conn z1 := by
    simpa [storeSource, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z1 .x10 c.conn data1
  obtain ⟨run2, f2⟩ := saveSlot c e 1 (by decide) s1 c.conn f1 pc1 stack1 read1
  let s2 := savedStep c 1 c.conn s1
  have pc2 : s2.regs.get? .PC = some (address c.base 12) := read_put _ _ _
  have stack2 : s2.regs.get? .x2 = some (frameBase c) := by
    simp (disch := decide) only [s2, savedStep, wordRegs, read_put_other, stack1]
  let z2 := put s2 .nextPC (address c.base 16)
  have data2 : z2.regs.get? .x11 = some c.clock := by
    simp (disch := decide) only [z2, s2, s1, s0, savedStep, firstResult, firstStage,
      wordRegs, read_put_other, e.clock]
  have read2 : (rX_bits (r (storeSource 2))).run z2 = .ok c.clock z2 := by
    simpa [storeSource, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z2 .x11 c.clock data2
  obtain ⟨run3, f3⟩ := saveSlot c e 2 (by decide) s2 c.clock f2 pc2 stack2 read2
  let s3 := savedStep c 2 c.clock s2
  have pc3 : s3.regs.get? .PC = some (address c.base 16) := read_put _ _ _
  have stack3 : s3.regs.get? .x2 = some (frameBase c) := by
    simp (disch := decide) only [s3, savedStep, wordRegs, read_put_other, stack2]
  let z3 := put s3 .nextPC (address c.base 20)
  have data3 : z3.regs.get? .x12 = some c.keep := by
    simp (disch := decide) only [z3, s3, s2, s1, s0, savedStep, firstResult, firstStage,
      wordRegs, read_put_other, e.keep]
  have read3 : (rX_bits (r (storeSource 3))).run z3 = .ok c.keep z3 := by
    simpa [storeSource, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z3 .x12 c.keep data3
  obtain ⟨run4, f4⟩ := saveSlot c e 3 (by decide) s3 c.keep f3 pc3 stack3 read3
  let s4 := savedStep c 3 c.keep s3
  have pc4 : s4.regs.get? .PC = some (address c.base 20) := read_put _ _ _
  have stack4 : s4.regs.get? .x2 = some (frameBase c) := by
    simp (disch := decide) only [s4, savedStep, wordRegs, read_put_other, stack3]
  have conn : s4.regs.get? .x10 = some c.conn := by
    simp (disch := decide) only [s4, s3, s2, s1, s0, savedStep, firstResult, firstStage,
      wordRegs, read_put_other, e.conn]
  have mem : s4.mem = (spilled c).mem := rfl
  have full := join run0 (join run1 (join run2 (join run3 run4)))
  exact ⟨s4, full, f4, mem, pc4, stack4, conn⟩

end Quic.IdleReset.RISCV64
