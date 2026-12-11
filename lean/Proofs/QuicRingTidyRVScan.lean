import Proofs.QuicRingTidyRVObserve
import Proofs.QuicRingTidyReference
import Proofs.QuicRingTidyRV

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Sail.ConcurrencyInterfaceV1.PreSail

set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

private theorem scanAdvance (base : Address) (i width : Nat) :
    scanPC base i + BitVec.ofNat 64 width = scanPC base (i + width) := by
  simp [scanPC, BitVec.add_assoc, BitVec.ofNat_add]

private theorem framePut {initial s : RAMMachine} (frame : ScanFrame initial s)
    (r : Register) (scratch : ScanScratch r) (v : RegisterType r) :
    ScanFrame initial (put s r v) := by
  refine ⟨?_, frame.2⟩
  intro q kept
  exact (read_put_other s r q v (fun same => kept (same.symm ▸ scratch))).trans (frame.1 q kept)

private theorem stageFrame {initial s : RAMMachine} (base : Address) (i width : Nat)
    (frame : ScanFrame initial s) : ScanFrame initial (scanStage base s i width) :=
  framePut frame .nextPC (by simp [ScanScratch]) _

private theorem scan_fetch {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (i : Fin sites.length) (even : offsets[i.val]! % 2 = 0)
    (pc : s.regs.get? .PC = some (scanPC base offsets[i.val]!)) :
    (fetch ()).run s = .ok sites[i.val].1.fetchResult s :=
  fetch_image mapping s base i pc (g.pcAligned _ even) (g.compressed s ram)
    (g.fetchAt s ram i pc)

private theorem scan_decode {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (i : Fin sites.length) : (sites[i.val].1.decode).run s = .ok sites[i.val].2 s :=
  decode_image s (g.compressed s ram) (g.noLanding s ram) i

private theorem stepCompressedWrite {mapping : LinuxMapping}
    {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (site : Fin sites.length) (i : Nat) (off : offsets[site.val]! = i)
    (even : i % 2 = 0) (half : BitVec 16) (bytes : sites[site.val].1 = .compressed half)
    (pc : s.regs.get? .PC = some (scanPC base i))
    (dst : Register) (value : RegisterType dst) (distinct : dst ≠ .nextPC)
    (effect : (executeScan sites[site.val].2).run (scanStage base s i 2) =
      .ok (.Retire_Success ()) (put (scanStage base s i 2) dst value)) :
    (retireFetched executeScan).run s = .ok true (scanWrite base s i 2 dst value) := by
  have fetch := scan_fetch g ram site (off ▸ even) (off ▸ pc)
  have decode := scan_decode g ram site
  rw [bytes] at fetch decode
  have ip : (put (scanStage base s i 2) dst value).regs.get? .nextPC = some (scanPC base (i + 2)) :=
    (read_put_other _ dst .nextPC _ (Ne.symm distinct)).trans (read_put _ .nextPC _)
  apply retire_compressed executeScan half _ _ _ pc fetch decode _ ip
  rw [show scanPC base i + 2#64 = scanPC base (i + 2) from scanAdvance base i 2]
  exact effect

private theorem branchEq (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx) (unequal : Bool) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 (if unequal then .BNE else .BEQ)).run s =
      .ok (.Retire_Success ())
        (if (if unequal then lhs != rhs else lhs == rhs) then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  cases unequal <;>
    simp only [if_true, Bool.false_eq_true, if_false, execute_BTYPE, run_bind, left, right,
      run_pure, run_read s .PC pc atPC, dest, jump]
  · cases h : lhs == rhs <;>
      simp only [h, Bool.false_eq_true, if_false, if_true, run_pure, run_bind,
        run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]
  · cases h : lhs == rhs <;>
      simp only [bne, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
        run_pure, run_bind, run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]

private theorem stepCompressedBranch {mapping : LinuxMapping}
    {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (site : Fin sites.length) (i dest : Nat) (off : offsets[site.val]! = i)
    (even : i % 2 = 0) (half : BitVec 16) (bytes : sites[site.val].1 = .compressed half)
    (pc : s.regs.get? .PC = some (scanPC base i)) (take : Bool)
    (effect : (executeScan sites[site.val].2).run (scanStage base s i 2) =
      .ok (.Retire_Success ())
        (if take then put (scanStage base s i 2) .nextPC (scanPC base dest)
         else scanStage base s i 2)) :
    (retireFetched executeScan).run s = .ok true (scanBranch base s i 2 dest take) := by
  have fetched := scan_fetch g ram site (off ▸ even) (off ▸ pc)
  have decoded := scan_decode g ram site
  rw [bytes] at fetched decoded
  have advance : scanPC base i + 2#64 = scanPC base (i + 2) := scanAdvance base i 2
  unfold scanBranch
  cases take
  · simp only [Bool.false_eq_true, if_false] at effect ⊢
    exact retire_compressed executeScan half _ _ _ pc fetched decoded (advance.symm ▸ effect)
      (read_put _ .nextPC _)
  · simp only [if_true] at effect ⊢
    exact retire_compressed executeScan half _ _ _ pc fetched decoded (advance.symm ▸ effect)
      (read_put _ .nextPC _)

private theorem readCount (s : RAMMachine) (v : Address) (h : s.regs.get? .x14 = some v) :
    (rX_bits (r 14)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 v h]

theorem count_guard {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 6))
    (count : Address) (atCount : s.regs.get? .x14 = some count) :
    (retireFetched executeScan).run s = .ok true (scanBranch base s 6 2 34 (count == 0)) := by
  apply stepCompressedBranch g ram ⟨3, by decide⟩ 6 34 rfl (by decide) 0xcf11 rfl pc
  let stage := scanStage base s 6 2
  have cp : stage.regs.get? .PC = some (scanPC base 6) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans pc
  have cv : stage.regs.get? .x14 = some count :=
    (read_put_other s .nextPC .x14 _ (by decide)).trans atCount
  have zero : (rX_bits (r 0)).run stage = .ok 0 stage := rfl
  have target : scanPC base 6 + sign_extend (m := 64) (28 : BitVec 13) = scanPC base 34 :=
    scanAdvance base 6 28
  exact branchEq stage _ _ count 0 28 (r 14) (r 0) false cp (readCount stage count cv)
    zero target (g.pcAligned 34 (by decide)) (g.compressed stage (stageFrame _ _ _ ram))

private theorem stepBaseWrite {mapping : LinuxMapping}
    {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (site : Fin sites.length) (i : Nat) (off : offsets[site.val]! = i)
    (even : i % 2 = 0) (word : BitVec 32) (bytes : sites[site.val].1 = .base word)
    (pc : s.regs.get? .PC = some (scanPC base i))
    (dst : Register) (value : RegisterType dst) (distinct : dst ≠ .nextPC)
    (effect : (executeScan sites[site.val].2).run (scanStage base s i 4) =
      .ok (.Retire_Success ()) (put (scanStage base s i 4) dst value)) :
    (retireFetched executeScan).run s = .ok true (scanWrite base s i 4 dst value) := by
  have fetched := scan_fetch g ram site (off ▸ even) (off ▸ pc)
  have decoded := scan_decode g ram site
  rw [bytes] at fetched decoded
  have ip : (put (scanStage base s i 4) dst value).regs.get? .nextPC = some (scanPC base (i + 4)) :=
    (read_put_other _ dst .nextPC _ (Ne.symm distinct)).trans (read_put _ .nextPC _)
  apply retire_base executeScan word _ _ _ pc fetched decoded _ ip
  rw [show scanPC base i + 4#64 = scanPC base (i + 4) from scanAdvance base i 4]
  exact effect

private theorem readX11 (s : RAMMachine) (v : Address) (h : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v h]

private theorem readX12 (s : RAMMachine) (v : Address) (h : s.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v h]

private theorem readX13 (s : RAMMachine) (v : Address) (h : s.regs.get? .x13 = some v) :
    (rX_bits (r 13)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v h]

private theorem readX15 (s : RAMMachine) (v : Address) (h : s.regs.get? .x15 = some v) :
    (rX_bits (r 15)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 v h]

private theorem shift_head {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 8))
    (head : Address) (known13 : s.regs.get? .x13 = some head) :
    (retireFetched executeScan).run s = .ok true (scanWrite base s 8 4 .x15 (head <<< 7)) := by
  apply stepBaseWrite g ram ⟨4, by decide⟩ 8 rfl (by decide) 0x00769793 rfl pc .x15 _ (by decide)
  let stage := scanStage base s 8 4
  have arg13 := readX13 stage head ((read_put_other s .nextPC .x13 _ (by decide)).trans known13)
  change (execute_SHIFTIOP 7 (r 13) (r 15) .SLLI).run stage = _
  simp only [execute_SHIFTIOP, run_bind, run_pure, arg13]
  rfl

private theorem add_ring {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 12))
    (offset : Address) (known15 : s.regs.get? .x15 = some offset)
    (ring : Address) (known11 : s.regs.get? .x11 = some ring) :
    (retireFetched executeScan).run s = .ok true (scanWrite base s 12 2 .x15 (offset + ring)) := by
  apply stepCompressedWrite g ram ⟨5, by decide⟩ 12 rfl (by decide) 0x97ae rfl pc .x15 _ (by decide)
  let stage := scanStage base s 12 2
  have arg15 := readX15 stage offset ((read_put_other s .nextPC .x15 _ (by decide)).trans known15)
  have arg11 := readX11 stage ring ((read_put_other s .nextPC .x11 _ (by decide)).trans known11)
  change (execute_RTYPE (r 11) (r 15) (r 15) .ADD).run stage = _
  simp only [execute_RTYPE, run_bind, run_pure, arg15, arg11]
  rfl

private theorem shift_info {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 16))
    (info : Address) (known15 : s.regs.get? .x15 = some info) :
    (retireFetched executeScan).run s = .ok true (scanWrite base s 16 2 .x15 (info >>> 24)) := by
  apply stepCompressedWrite g ram ⟨7, by decide⟩ 16 rfl (by decide) 0x83e1 rfl pc .x15 _ (by decide)
  let stage := scanStage base s 16 2
  have arg15 := readX15 stage info ((read_put_other s .nextPC .x15 _ (by decide)).trans known15)
  change (execute_SHIFTIOP 24 (r 15) (r 15) .SRLI).run stage = _
  simp only [execute_SHIFTIOP, run_bind, run_pure, arg15]
  rfl

private theorem mask_live {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 18))
    (bits : Address) (known15 : s.regs.get? .x15 = some bits) :
    (retireFetched executeScan).run s = .ok true (scanWrite base s 18 2 .x15 (bits &&& 1)) := by
  apply stepCompressedWrite g ram ⟨8, by decide⟩ 18 rfl (by decide) 0x8b85 rfl pc .x15 _ (by decide)
  let stage := scanStage base s 18 2
  have arg15 := readX15 stage bits ((read_put_other s .nextPC .x15 _ (by decide)).trans known15)
  change (execute_ITYPE 1 (r 15) (r 15) .ANDI).run stage = _
  simp only [execute_ITYPE, run_bind, run_pure, arg15]
  rfl

private theorem decrement_count {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 22))
    (count : Address) (known14 : s.regs.get? .x14 = some count) :
    (retireFetched executeScan).run s = .ok true (scanWrite base s 22 2 .x14 (count + (-1))) := by
  apply stepCompressedWrite g ram ⟨10, by decide⟩ 22 rfl (by decide) 0x177d rfl pc .x14 _ (by decide)
  let stage := scanStage base s 22 2
  have arg14 := readCount stage count ((read_put_other s .nextPC .x14 _ (by decide)).trans known14)
  change (execute_ITYPE (-1) (r 14) (r 14) .ADDI).run stage = _
  simp only [execute_ITYPE, run_bind, run_pure, arg14]
  rfl

private theorem increment_head {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 24))
    (head : Address) (known13 : s.regs.get? .x13 = some head) :
    (retireFetched executeScan).run s = .ok true (scanWrite base s 24 2 .x13 (head + 1)) := by
  apply stepCompressedWrite g ram ⟨11, by decide⟩ 24 rfl (by decide) 0x0685 rfl pc .x13 _ (by decide)
  let stage := scanStage base s 24 2
  have arg13 := readX13 stage head ((read_put_other s .nextPC .x13 _ (by decide)).trans known13)
  change (execute_ITYPE 1 (r 13) (r 13) .ADDI).run stage = _
  simp only [execute_ITYPE, run_bind, run_pure, arg13]
  rfl

private theorem clear_head {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 30)) :
    (retireFetched executeScan).run s = .ok true (scanWrite base s 30 2 .x13 (0)) := by
  apply stepCompressedWrite g ram ⟨13, by decide⟩ 30 rfl (by decide) 0x4681 rfl pc .x13 _ (by decide)
  let stage := scanStage base s 30 2
  change (execute_ITYPE 0 (r 0) (r 13) .ADDI).run stage = _
  rfl

private theorem load_info {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 14))
    (address : Address) (known : s.regs.get? .x15 = some address)
    (slot : ∃ i : Nat, i < capacity.toNat ∧ address = ring + (BitVec.ofNat 64 i <<< 7)) :
    (retireFetched executeScan).run s =
      .ok true (scanWrite base s 14 2 .x15 (mappedBytes mapping (address + 16) 8)) := by
  apply stepCompressedWrite g ram ⟨6, by decide⟩ 14 rfl (by decide) 0x6b9c rfl pc .x15 _ (by decide)
  let stage := scanStage base s 14 2
  have stagePC : stage.regs.get? .PC = some (scanPC base 14) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans pc
  have stageReg : stage.regs.get? .x15 = some address :=
    (read_put_other s .nextPC .x15 _ (by decide)).trans known
  obtain ⟨readable, aligned, unmasked, ⟨status, statusKnown, mprv⟩, user, mode, modeKnown⟩ :=
    g.loadAt stage address (stageFrame _ _ _ ram) slot stagePC stageReg
  have load := registerWordRead (r 15) (readX15 stage address stageReg) unmasked status mode
    statusKnown mprv user modeKnown readable aligned
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run stage = .ok () stage := rfl
  change (execute_LOAD 16 (r 15) (r 15) false 8).run stage = _
  simp only [execute_LOAD, run_bind, width]
  erw [load]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run stage = _
  have extended (w : Address) : extend_value (k_n := 64) false w = w := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  rw [extended]
  rfl

private theorem live_guard {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 20))
    (live : Address) (known : s.regs.get? .x15 = some live) :
    (retireFetched executeScan).run s = .ok true (scanBranch base s 20 2 34 (live != 0)) := by
  apply stepCompressedBranch g ram ⟨9, by decide⟩ 20 34 rfl (by decide) 0xe799 rfl pc
  let stage := scanStage base s 20 2
  have atPC : stage.regs.get? .PC = some (scanPC base 20) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans pc
  have atLive : stage.regs.get? .x15 = some live :=
    (read_put_other s .nextPC .x15 _ (by decide)).trans known
  have zero : (rX_bits (r 0)).run stage = .ok 0 stage := rfl
  have target : scanPC base 20 + sign_extend (m := 64) (14 : BitVec 13) = scanPC base 34 :=
    scanAdvance base 20 14
  exact branchEq stage _ _ live 0 14 (r 15) (r 0) true atPC (readX15 stage live atLive)
    zero target (g.pcAligned 34 (by decide)) (g.compressed stage (stageFrame _ _ _ ram))

private theorem wrap_guard {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 26))
    (head capacity : Address) (knownHead : s.regs.get? .x13 = some head)
    (knownCap : s.regs.get? .x12 = some capacity) :
    (retireFetched executeScan).run s = .ok true (scanBranch base s 26 4 6 (head != capacity)) := by
  let stage := scanStage base s 26 4
  have atPC : stage.regs.get? .PC = some (scanPC base 26) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans pc
  have atHead : stage.regs.get? .x13 = some head :=
    (read_put_other s .nextPC .x13 _ (by decide)).trans knownHead
  have atCap : stage.regs.get? .x12 = some capacity :=
    (read_put_other s .nextPC .x12 _ (by decide)).trans knownCap
  have target : scanPC base 26 + sign_extend (m := 64) (-20 : BitVec 13) = scanPC base 6 := by
    unfold scanPC
    rw [BitVec.add_assoc]
    congr 1
  have effect := branchEq stage _ _ head capacity (-20) (r 13) (r 12) true atPC
    (readX13 stage head atHead) (readX12 stage capacity atCap)
    target (g.pcAligned 6 (by decide)) (g.compressed stage (stageFrame _ _ _ ram))
  have fetched := scan_fetch g ram ⟨12, by decide⟩ (by decide) pc
  have decoded := scan_decode g ram ⟨12, by decide⟩
  have advance : scanPC base 26 + 4#64 = scanPC base 30 := scanAdvance base 26 4
  have actual : (executeScan (.BTYPE (-20, r 12, r 13, .BNE))).run
      (put s .nextPC (scanPC base 26 + 4#64)) =
        .ok (.Retire_Success ()) (if head != capacity then put stage .nextPC (scanPC base 6) else stage) := by
    rw [advance]
    exact effect
  unfold scanBranch
  cases h : head != capacity
  · simp only [h, Bool.false_eq_true, if_false] at actual ⊢
    exact retire_base executeScan 0xfec696e3 _ _ _ pc fetched decoded actual (read_put _ .nextPC _)
  · simp only [h, if_true] at actual ⊢
    exact retire_base executeScan 0xfec696e3 _ _ _ pc fetched decoded actual (read_put _ .nextPC _)

private theorem jump_loop {mapping : LinuxMapping} {initial s : RAMMachine} {base ring capacity : Address}
    (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 32)) :
    (retireFetched executeScan).run s = .ok true (scanBranch base s 32 2 6 true) := by
  apply stepCompressedBranch g ram ⟨14, by decide⟩ 32 6 rfl (by decide) 0xb7dd rfl pc
  let stage := scanStage base s 32 2
  have atPC : stage.regs.get? .PC = some (scanPC base 32) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans pc
  have atNext : stage.regs.get? .nextPC = some (scanPC base 34) :=
    read_put _ .nextPC _
  have target : scanPC base 32 + sign_extend (m := 64) (2097126 : BitVec 21) = scanPC base 6 := by
    unfold scanPC
    rw [BitVec.add_assoc]
    congr 1
  have nr : (get_next_pc ()).run stage = .ok (scanPC base 34) stage :=
    run_read stage .nextPC _ atNext
  have wr (a : RAMMachine) : (wX_bits (r 0) (scanPC base 34)).run a = .ok () a := rfl
  change (execute_JAL 2097126 (r 0)).run stage = _
  simp only [execute_JAL, run_bind, run_pure, run_read stage .PC _ atPC,
    nr, target,
    permit_jump stage _ (g.pcAligned 6 (by decide)) (g.compressed stage (stageFrame _ _ _ ram)), wr, if_true]
  rfl

private theorem writeFrame {initial s : RAMMachine} (base : Address) (i width : Nat)
    (frame : ScanFrame initial s) (r : Register) (scratch : ScanScratch r) (value : RegisterType r) :
    ScanFrame initial (scanWrite base s i width r value) :=
  framePut (framePut (stageFrame _ _ _ frame) r scratch value) .PC (by simp [ScanScratch]) _

private theorem branchFrame {initial s : RAMMachine} (base : Address) (i width target : Nat)
    (frame : ScanFrame initial s) (take : Bool) :
    ScanFrame initial (scanBranch base s i width target take) := by
  cases take
  · exact framePut (stageFrame _ _ _ frame) .PC (by simp [ScanScratch]) _
  · exact framePut (framePut (stageFrame _ _ _ frame) .nextPC (by simp [ScanScratch]) _)
      .PC (by simp [ScanScratch]) _

private theorem scanWritePC (base : Address) (s : RAMMachine) (i width : Nat)
    (reg : Register) (value : RegisterType reg) :
    (scanWrite base s i width reg value).regs.get? .PC = some (scanPC base (i + width)) :=
  read_put _ .PC _

private theorem scanBranchPC (base : Address) (s : RAMMachine) (i width dest : Nat) (take : Bool) :
    (scanBranch base s i width dest take).regs.get? .PC =
      some (scanPC base (if take then dest else i + width)) :=
  read_put _ .PC _

private theorem writeReg (base : Address) (s : RAMMachine) (i width : Nat)
    (q : Register) (value : RegisterType q) (notPC : q ≠ .PC) :
    (scanWrite base s i width q value).regs.get? q = some value :=
  (read_put_other _ .PC q _ notPC).trans (read_put _ q _)

private theorem writeOther (base : Address) (s : RAMMachine) (i width : Nat)
    (q r : Register) (value : RegisterType r) (notPC : q ≠ .PC)
    (notNext : q ≠ .nextPC) (different : q ≠ r) :
    (scanWrite base s i width r value).regs.get? q = s.regs.get? q :=
  (read_put_other _ .PC q _ notPC).trans
    ((read_put_other _ r q _ different).trans (read_put_other _ .nextPC q _ notNext))

private theorem branchOther (base : Address) (s : RAMMachine) (i width dest : Nat) (take : Bool)
    (q : Register) (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (scanBranch base s i width dest take).regs.get? q = s.regs.get? q := by
  cases take
  · exact (read_put_other _ .PC q _ notPC).trans (read_put_other _ .nextPC q _ notNext)
  · exact (read_put_other _ .PC q _ notPC).trans
      ((read_put_other _ .nextPC q _ notNext).trans (read_put_other _ .nextPC q _ notNext))

private theorem archPC (s : RAMMachine) (pc : Address) (known : s.regs.get? .PC = some pc) :
    (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc known

private theorem code_ne (base : Address) (i j : Nat)
    (different : (BitVec.ofNat 64 i) ≠ (BitVec.ofNat 64 j)) :
    (scanPC base i == scanPC base j) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro same
  have delta := congrArg (fun address : Address => address - base) same
  change (base + BitVec.ofNat 64 i) - base = (base + BitVec.ofNat 64 j) - base at delta
  rw [BitVec.add_comm base, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at delta
  exact different delta

private theorem scanIteration_correct {mapping : LinuxMapping} {initial s : RAMMachine}
    {base ring capacity : Address} (g : ScanPlatform mapping initial base ring capacity) (ram : ScanFrame initial s)
    (pc : s.regs.get? .PC = some (scanPC base 6)) (head count : Address)
    (atRing : s.regs.get? .x11 = some ring) (atCapacity : s.regs.get? .x12 = some capacity)
    (atHead : s.regs.get? .x13 = some head) (atCount : s.regs.get? .x14 = some count)
    (inside : head.toNat < capacity.toNat) :
    let live := (((mappedBytes mapping (ring + (head <<< 7) + 16) 8) >>> 24) &&& 1) != 0
    let stop := count == 0 || live
    let wraps := head + 1 == capacity
    let steps := if count == 0 then 1 else if live then 7 else if wraps then 12 else 10
    ∃ after, (scanIteration base).run s = .ok (if stop then .done steps else .again steps) after ∧
      ScanFrame initial after ∧
      after.regs.get? .PC = some (scanPC base (if stop then 34 else 6)) ∧
      after.regs.get? .x13 = some (if stop then head else if wraps then 0 else head + 1) ∧
      after.regs.get? .x14 = some (if stop then count else count + (-1)) ∧
      Fetched base executeScan
        (if count == 0 then [event base 6 none none] else
          probeEvents base ((head <<< 7) + ring) ++ if live then [] else retireEvents base wraps)
        s after := by
  intro live stop wraps steps
  have o0 : observe base s = some (event base 6 none none) := observe_at pc (by decide)
  have step0 := count_guard g ram pc count atCount
  by_cases zero : count == 0
  · have empty : count = 0 := eq_of_beq zero
    let after := scanBranch base s 6 2 34 true
    have step : (retireFetched executeScan).run s = .ok true after := by
      simpa only [zero] using step0
    have afterPC : after.regs.get? .PC = some (scanPC base 34) :=
      scanBranchPC base s 6 2 34 true
    have enter : (scanRetire 1).run s = .ok true after := by
      simp only [scanRetire, run_bind, step, if_true, run_pure]
    have afterHead := (branchOther base s 6 2 34 true .x13 (by decide) (by decide)).trans atHead
    have afterCount := (branchOther base s 6 2 34 true .x14 (by decide) (by decide)).trans atCount
    refine ⟨after, ?_, branchFrame base 6 2 34 ram true, ?_, ?_, ?_, ?_⟩
    · simp only [scanIteration, run_bind, run_pure, enter, archPC _ _ afterPC, stop, steps,
        zero, Bool.true_or, Bool.not_true, beq_self_eq_true, Bool.false_eq_true, if_true, if_false]
    · simpa [stop, zero, empty] using afterPC
    · simpa [stop, zero, empty] using afterHead
    · simpa [stop, zero, empty] using afterCount
    · simp only [zero, if_true]
      exact .next o0 step (.done _)
  · have nonzero : (count == 0) = false := Bool.eq_false_iff.mpr zero
    let s0 := scanBranch base s 6 2 34 false
    let s1 := scanWrite base s0 8 4 .x15 (head <<< 7)
    let s2 := scanWrite base s1 12 2 .x15 ((head <<< 7) + ring)
    let info := mappedBytes mapping ((head <<< 7) + ring + 16) 8
    let s3 := scanWrite base s2 14 2 .x15 info
    let s4 := scanWrite base s3 16 2 .x15 (info >>> 24)
    let s5 := scanWrite base s4 18 2 .x15 ((info >>> 24) &&& 1)
    let s6 := scanBranch base s5 20 2 34 live
    have k0 : (retireFetched executeScan).run s = .ok true s0 := by simpa only [nonzero] using step0
    have f0 := branchFrame base 6 2 34 ram false
    have p0 := scanBranchPC base s 6 2 34 false
    have h0 := (branchOther base s 6 2 34 false .x13 (by decide) (by decide)).trans atHead
    have k1 : (retireFetched executeScan).run s0 = .ok true s1 := shift_head g f0 p0 head h0
    have f1 := writeFrame base 8 4 f0 .x15 (by simp [ScanScratch]) (head <<< 7)
    have p1 := scanWritePC base s0 8 4 .x15 (head <<< 7)
    have r1 : s1.regs.get? .x11 = some ring := f1.1 .x11 (by simp [ScanScratch]) |>.trans
      ((ram.1 .x11 (by simp [ScanScratch])).symm.trans atRing)
    have k2 : (retireFetched executeScan).run s1 = .ok true s2 :=
      add_ring g f1 p1 _ (writeReg base s0 8 4 .x15 _ (by decide)) ring r1
    have f2 := writeFrame base 12 2 f1 .x15 (by simp [ScanScratch]) ((head <<< 7) + ring)
    have p2 := scanWritePC base s1 12 2 .x15 ((head <<< 7) + ring)
    have inRing : ∃ i : Nat, i < capacity.toNat ∧
        (head <<< 7) + ring = ring + (BitVec.ofNat 64 i <<< 7) := by
      exact ⟨head.toNat, inside, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]⟩
    have k3 : (retireFetched executeScan).run s2 = .ok true s3 :=
      load_info g f2 p2 _ (writeReg base s1 12 2 .x15 _ (by decide)) inRing
    have f3 := writeFrame base 14 2 f2 .x15 (by simp [ScanScratch]) info
    have p3 := scanWritePC base s2 14 2 .x15 info
    have k4 : (retireFetched executeScan).run s3 = .ok true s4 :=
      shift_info g f3 p3 _ (writeReg base s2 14 2 .x15 _ (by decide))
    have f4 := writeFrame base 16 2 f3 .x15 (by simp [ScanScratch]) (info >>> 24)
    have p4 := scanWritePC base s3 16 2 .x15 (info >>> 24)
    have k5 : (retireFetched executeScan).run s4 = .ok true s5 :=
      mask_live g f4 p4 _ (writeReg base s3 16 2 .x15 _ (by decide))
    have f5 := writeFrame base 18 2 f4 .x15 (by simp [ScanScratch]) ((info >>> 24) &&& 1)
    have p5 := scanWritePC base s4 18 2 .x15 ((info >>> 24) &&& 1)
    have k6 : (retireFetched executeScan).run s5 = .ok true s6 := by
      have tested := live_guard g f5 p5 _ (writeReg base s4 18 2 .x15 _ (by decide))
      simpa only [s6, live, info, BitVec.add_comm ring (head <<< 7)] using tested
    have f6 := branchFrame base 20 2 34 f5 live
    have p6 : s6.regs.get? .PC = some (scanPC base (if live then 34 else 22)) :=
      scanBranchPC base s5 20 2 34 live
    have keep (q : Register) (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) (notX15 : q ≠ .x15) :
        s6.regs.get? q = s.regs.get? q := by
      unfold s6 s5 s4 s3 s2 s1 s0
      simp only [branchOther _ _ _ _ _ _ q notPC notNext, writeOther _ _ _ _ q .x15 _ notPC notNext notX15]
    have h6 := (keep .x13 (by decide) (by decide) (by decide)).trans atHead
    have c6 := (keep .x14 (by decide) (by decide) (by decide)).trans atCount
    have probe : (scanRetire 6).run s0 = .ok true s6 := by
      simp only [scanRetire, run_bind, k1, k2, k3, k4, k5, k6, if_true, run_pure]
    have enter : (scanRetire 1).run s = .ok true s0 := by
      simp only [scanRetire, run_bind, k0, if_true, run_pure]
    have startPC : (get_arch_pc ()).run s0 = .ok (scanPC base 8) s0 := archPC _ _ p0
    have falls : (scanPC base 8 == scanPC base 34) = false := code_ne base 8 34 (by decide)
    have o1 : observe base s0 = some (event base 8 none none) := observe_at p0 (by decide)
    have o2 : observe base s1 = some (event base 12 none none) := observe_at p1 (by decide)
    have o4 : observe base s3 = some (event base 16 none none) := observe_at p3 (by decide)
    have o5 : observe base s4 = some (event base 18 none none) := observe_at p4 (by decide)
    have o6 : observe base s5 = some (event base 20 none none) := observe_at p5 (by decide)
    have o3 : observe base s2 = some (event base 14 (some ((head <<< 7) + ring + 16, 8)) none) := by
      rw [observe_at p2 (by decide)]
      let stage := put s2 .nextPC (scanPC base 14 + 2)
      have atReg : stage.regs.get? .x15 = some ((head <<< 7) + ring) :=
        (read_put_other s2 .nextPC .x15 _ (by decide)).trans
          (writeReg base s1 12 2 .x15 _ (by decide))
      change some (event base 14 (operand stage (r 15) 16) none) = _
      rw [observe_register (readX15 stage _ atReg)]
    have observedProbe : Fetched base executeScan (probeEvents base ((head <<< 7) + ring)) s s6 :=
      .next o0 k0 (.next o1 k1 (.next o2 k2 (.next o3 k3 (.next o4 k4
        (.next o5 k5 (.next o6 k6 (.done _)))))))
    by_cases isLive : live
    · have exitPC : s6.regs.get? .PC = some (scanPC base 34) := by simpa only [isLive, if_true] using p6
      refine ⟨s6, ?_, f6, ?_, ?_, ?_, ?_⟩
      · simp only [scanIteration, run_bind, run_pure, enter, startPC, falls, probe, archPC _ _ exitPC,
          stop, steps, nonzero, isLive, Bool.false_or, Bool.not_true, beq_self_eq_true, Bool.false_eq_true, if_true, if_false]
      · simpa only [stop, nonzero, isLive, Bool.false_or, if_true] using exitPC
      · simpa only [stop, nonzero, isLive, Bool.false_or, if_true] using h6
      · simpa only [stop, nonzero, isLive, Bool.false_or, if_true] using c6
      · simpa only [nonzero, isLive, Bool.false_eq_true, if_false, if_true, List.append_nil]
          using observedProbe
    · have dead : live = false := Bool.eq_false_iff.mpr isLive
      have retirePC : s6.regs.get? .PC = some (scanPC base 22) := by
        simpa only [dead, Bool.false_eq_true, if_false] using p6
      let s7 := scanWrite base s6 22 2 .x14 (count + (-1))
      let s8 := scanWrite base s7 24 2 .x13 (head + 1)
      let s9 := scanBranch base s8 26 4 6 (!wraps)
      have k7 : (retireFetched executeScan).run s6 = .ok true s7 :=
        decrement_count g f6 retirePC count c6
      have f7 := writeFrame base 22 2 f6 .x14 (by simp [ScanScratch]) (count + (-1))
      have p7 := scanWritePC base s6 22 2 .x14 (count + (-1))
      have h7 := (writeOther base s6 22 2 .x13 .x14 (count + (-1)) (by decide) (by decide) (by decide)).trans h6
      have k8 : (retireFetched executeScan).run s7 = .ok true s8 :=
        increment_head g f7 p7 head h7
      have f8 := writeFrame base 24 2 f7 .x13 (by simp [ScanScratch]) (head + 1)
      have p8 := scanWritePC base s7 24 2 .x13 (head + 1)
      have h8 := writeReg base s7 24 2 .x13 (head + 1) (by decide)
      have cap8 := (f8.1 .x12 (by simp [ScanScratch])).trans ((ram.1 .x12 (by simp [ScanScratch])).symm.trans atCapacity)
      have k9 : (retireFetched executeScan).run s8 = .ok true s9 :=
        wrap_guard g f8 p8 _ capacity h8 cap8
      have f9 := branchFrame base 26 4 6 f8 (!wraps)
      have p9 : s9.regs.get? .PC = some (scanPC base (if !wraps then 6 else 30)) :=
        scanBranchPC base s8 26 4 6 (!wraps)
      have h9 : s9.regs.get? .x13 = some (head + 1) := (branchOther base s8 26 4 6 (!wraps) .x13 (by decide) (by decide)).trans h8
      have c9 : s9.regs.get? .x14 = some (count + (-1)) := by
        unfold s9 s8
        rw [branchOther _ _ _ _ _ _ .x14 (by decide) (by decide),
          writeOther _ _ _ _ .x14 .x13 _ (by decide) (by decide) (by decide)]
        exact writeReg base s6 22 2 .x14 _ (by decide)
      have retirement : (scanRetire 3).run s6 = .ok true s9 := by
        simp only [scanRetire, run_bind, k7, k8, k9, if_true, run_pure]
      have deadFalls := code_ne base 22 34 (by decide)
      have o7 : observe base s6 = some (event base 22 none none) := observe_at retirePC (by decide)
      have o8 : observe base s7 = some (event base 24 none none) := observe_at p7 (by decide)
      have o9 : observe base s8 = some (event base 26 none none) := observe_at p8 (by decide)
      by_cases wrap : wraps
      · have resetPC : s9.regs.get? .PC = some (scanPC base 30) := by simpa [wrap] using p9
        let s10 := scanWrite base s9 30 2 .x13 0
        let after := scanBranch base s10 32 2 6 true
        have k10 : (retireFetched executeScan).run s9 = .ok true s10 := clear_head g f9 resetPC
        have f10 := writeFrame base 30 2 f9 .x13 (by simp [ScanScratch]) 0
        have p10 := scanWritePC base s9 30 2 .x13 0
        have k11 : (retireFetched executeScan).run s10 = .ok true after := jump_loop g f10 p10
        have tail : (scanRetire 2).run s9 = .ok true after := by
          simp only [scanRetire, run_bind, k10, k11, if_true, run_pure]
        have jumpFalls := code_ne base 30 6 (by decide)
        refine ⟨after, ?_, branchFrame base 32 2 6 f10 true, ?_, ?_, ?_, ?_⟩
        · simp only [scanIteration, run_bind, run_pure, enter, startPC, falls, probe, archPC _ _ retirePC,
            deadFalls, retirement, archPC _ _ resetPC, jumpFalls, tail, stop, steps, nonzero, dead, wrap, Bool.false_or, Bool.not_true, beq_self_eq_true, Bool.false_eq_true, if_true, if_false]
        · simpa only [stop, nonzero, dead, Bool.false_or, Bool.false_eq_true, if_false] using scanBranchPC base s10 32 2 6 true
        · simp only [stop, nonzero, dead, Bool.false_or, Bool.false_eq_true, if_false, wrap, if_true]
          exact (branchOther base s10 32 2 6 true .x13 (by decide) (by decide)).trans
            (writeReg base s9 30 2 .x13 0 (by decide))
        · simp only [stop, nonzero, dead, Bool.false_or, Bool.false_eq_true, if_false]
          exact (branchOther base s10 32 2 6 true .x14 (by decide) (by decide)).trans
            ((writeOther base s9 30 2 .x14 .x13 0 (by decide) (by decide) (by decide)).trans c9)
        · have o10 : observe base s9 = some (event base 30 none none) := observe_at resetPC (by decide)
          have o11 : observe base s10 = some (event base 32 none none) := observe_at p10 (by decide)
          simp only [nonzero, dead, wrap, Bool.false_eq_true, if_false, retireEvents, if_true]
          exact fetchedAppend observedProbe
            (.next o7 k7 (.next o8 k8 (.next o9 k9 (.next o10 k10 (.next o11 k11 (.done _))))))
      · have noWrap : wraps = false := Bool.eq_false_iff.mpr wrap
        have loopPC : s9.regs.get? .PC = some (scanPC base 6) := by simpa [noWrap] using p9
        refine ⟨s9, ?_, f9, ?_, ?_, ?_, ?_⟩
        · simp only [scanIteration, run_bind, run_pure, enter, startPC, falls, probe, archPC _ _ retirePC,
            deadFalls, retirement, archPC _ _ loopPC, stop, steps, nonzero, dead, noWrap, Bool.false_or, Bool.not_true, beq_self_eq_true, Bool.false_eq_true, if_true, if_false]
        · simpa only [stop, nonzero, dead, Bool.false_or, Bool.false_eq_true, if_false] using loopPC
        · simpa only [stop, nonzero, dead, noWrap, Bool.false_or, Bool.false_eq_true, if_false] using h9
        · simpa only [stop, nonzero, dead, Bool.false_or, Bool.false_eq_true, if_false] using c9
        · simp only [nonzero, dead, noWrap, Bool.false_eq_true, if_false, retireEvents, List.append_nil]
          exact fetchedAppend observedProbe (.next o7 k7 (.next o8 k8 (.next o9 k9 (.done _))))

private theorem headIncrement (head capacity : Address) (valid : head.toNat < capacity.toNat) :
    (head + 1#64).toNat = head.toNat + 1 := by
  have capBound := capacity.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem countDecrement (count : Address) (n : Nat) (eq : count.toNat = n + 1) :
    (count + (-1 : Address)).toNat = n := by
  have bound := count.isLt
  have negative : ((-1 : Address)).toNat = 2^64 - 1 := by decide +kernel
  rw [BitVec.toNat_add, negative]
  rw [show count.toNat + (2^64 - 1) = 2^64 + n by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

private theorem loop_correct (mapping : LinuxMapping) (initial : RAMMachine)
    (base ring capacity : Address) (g : ScanPlatform mapping initial base ring capacity) (n : Nat)
    (s : RAMMachine) (head count : Address) (countNat : count.toNat = n)
    (ram : ScanFrame initial s) (pc : s.regs.get? .PC = some (scanPC base 6))
    (atRing : s.regs.get? .x11 = some ring) (atCap : s.regs.get? .x12 = some capacity)
    (atHead : s.regs.get? .x13 = some head) (atCount : s.regs.get? .x14 = some count)
    (inside : head.toNat < capacity.toNat) :
    let result := scan (mappedLive mapping ring) capacity.toNat head.toNat n
    ∃ steps after, (scanLoop base (n + 1)).run s = .ok (some steps) after ∧
      steps ≤ 12 * n + 7 ∧ ScanFrame initial after ∧
      after.regs.get? .PC = some (scanPC base 34) ∧
      after.regs.get? .x13 = some (BitVec.ofNat 64 result.1) ∧
      after.regs.get? .x14 = some (BitVec.ofNat 64 result.2.1) ∧
      Fetched base executeScan (scanEvents base ring (mappedLive mapping ring) capacity.toNat head.toNat n)
        s after := by
  induction n generalizing s head count with
  | zero =>
    intro result
    obtain ⟨after, step, frame, ip, h, c, observed⟩ :=
      scanIteration_correct g ram pc head count atRing atCap atHead atCount inside
    have empty : count = 0 := BitVec.eq_of_toNat_eq countNat
    have step' : (scanIteration base).run s = .ok (.done 1) after := by simpa [empty] using step
    have loop : (scanLoop base 1).run s = .ok (some 1) after := by
      simp only [scanLoop, run_bind, step', run_pure]
    refine ⟨1, after, loop, by decide, frame, ?_, ?_, ?_, ?_⟩
    · simpa [empty] using ip
    · simpa [empty, result, scan, BitVec.ofNat_toNat] using h
    · simpa [empty, result, scan] using c
    · simpa only [empty, beq_self_eq_true, if_true, scanEvents] using observed
  | succ n ih =>
    intro result
    obtain ⟨after, step, frame, ip, h, c, observed⟩ :=
      scanIteration_correct g ram pc head count atRing atCap atHead atCount inside
    have nonzero : (count == 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro e
      rw [e] at countNat
      simp at countNat
    let live := mappedLive mapping ring head.toNat
    have liveEq : ((mappedBytes mapping (ring + (head <<< 7) + 16) 8 >>> 24) &&& 1 != 0) = live := by
      simp [live, mappedLive, BitVec.ofNat_toNat]
    by_cases alive : live
    · have step' : (scanIteration base).run s = .ok (.done 7) after := by
        simpa only [nonzero, liveEq, alive, Bool.false_or, Bool.false_eq_true, if_false, if_true] using step
      have loop : (scanLoop base (n + 1 + 1)).run s = .ok (some 7) after := by
        simp only [scanLoop, run_bind, step', run_pure]
      have scanAlive : mappedLive mapping ring head.toNat = true := alive
      refine ⟨7, after, loop, by omega, frame, ?_, ?_, ?_, ?_⟩
      · simpa only [nonzero, liveEq, alive, Bool.false_or, if_true] using ip
      · simpa only [nonzero, liveEq, alive, Bool.false_or, if_true, result, scan, scanAlive, BitVec.ofNat_toNat] using h
      · have countEq : (BitVec.ofNat 64 (n + 1)) = count := by
          rw [← countNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        simpa only [nonzero, liveEq, alive, Bool.false_or, if_true, result, scan, scanAlive, countEq] using c
      · simpa only [nonzero, liveEq, alive, scanAlive, scanEvents, Bool.false_eq_true, if_false, if_true,
          BitVec.ofNat_toNat, BitVec.setWidth_eq] using observed
    · have dead : live = false := Bool.eq_false_iff.mpr alive
      let wraps := (head + 1#64) == capacity
      let head' : Address := if wraps then 0 else head + 1
      let count' : Address := count + (-1)
      let work := if wraps then 12 else 10
      have step' : (scanIteration base).run s = .ok (.again work) after := by
        simpa only [nonzero, liveEq, dead, Bool.false_or, Bool.false_eq_true, if_false, work, wraps] using step
      have pc' : after.regs.get? .PC = some (scanPC base 6) := by
        simpa only [nonzero, liveEq, dead, Bool.false_or, Bool.false_eq_true, if_false] using ip
      have h' : after.regs.get? .x13 = some head' := by
        simpa only [nonzero, liveEq, dead, Bool.false_or, Bool.false_eq_true, if_false, head', wraps] using h
      have c' : after.regs.get? .x14 = some count' := by
        simpa only [nonzero, liveEq, dead, Bool.false_or, Bool.false_eq_true, if_false, count'] using c
      have ring' := (frame.1 .x11 (by simp [ScanScratch])).trans
        ((ram.1 .x11 (by simp [ScanScratch])).symm.trans atRing)
      have cap' := (frame.1 .x12 (by simp [ScanScratch])).trans
        ((ram.1 .x12 (by simp [ScanScratch])).symm.trans atCap)
      have headNat : head'.toNat = advanceHead capacity.toNat head.toNat := by
        have inc := headIncrement head capacity inside
        by_cases rolls : head + 1#64 = capacity
        · have same := congrArg BitVec.toNat rolls
          rw [inc] at same
          simp [head', wraps, rolls, advanceHead, same]
        · have diff : head.toNat + 1 ≠ capacity.toNat := fun eq =>
            rolls (BitVec.eq_of_toNat_eq (inc.trans eq))
          simp [head', wraps, rolls, advanceHead, diff, inc]
      have inside' : head'.toNat < capacity.toNat := by
        rw [headNat]
        unfold advanceHead
        split <;> omega
      obtain ⟨tail, final, run, budget, finalFrame, finalPC, finalHead, finalCount, finalObserved⟩ :=
        ih after head' count' (countDecrement count n countNat) frame pc' ring' cap' h' c' inside'
      have loop : (scanLoop base (n + 1 + 1)).run s = .ok (some (work + tail)) final := by
        rw [scanLoop]
        simp only [run_bind, step', run, run_pure, Option.map_some]
      have workBound : work ≤ 12 := by unfold work; split <;> decide
      have scanDead : mappedLive mapping ring head.toNat = false := dead
      refine ⟨work + tail, final, loop, by omega, finalFrame, finalPC, ?_, ?_, ?_⟩
      · simpa only [result, scan, scanDead, Bool.false_eq_true, if_false, headNat] using finalHead
      · simpa only [result, scan, scanDead, Bool.false_eq_true, if_false, headNat] using finalCount

      · have wrapNat : (head + 1#64 == capacity) = (head.toNat + 1 == capacity.toNat) := by
          rw [← headIncrement head capacity inside]
          by_cases equal : head + 1#64 = capacity
          · simp only [equal, beq_self_eq_true]
          · have unequalNat : (head + 1#64).toNat ≠ capacity.toNat :=
              fun h => equal (BitVec.eq_of_toNat_eq h)
            rw [beq_eq_false_iff_ne.mpr equal, beq_eq_false_iff_ne.mpr unequalNat]
        simp only [scanEvents, scanDead, Bool.false_eq_true, if_false, ← headNat,
          BitVec.ofNat_toNat, BitVec.setWidth_eq, ← wrapNat, ← List.append_assoc]
        exact fetchedAppend
          (by simpa only [nonzero, liveEq, dead, Bool.false_eq_true, if_false] using observed)
          finalObserved

theorem scan_trace : ScanTraceExpected := by
  intro mapping initial s base ring capacity head count g ram pc atRing atCap atHead atCount inside refHead refCount
  obtain ⟨steps, after, run, bound, frame, endPC, endHead, endCount, observed⟩ :=
    loop_correct mapping initial base ring capacity g count.toNat s head count rfl ram pc
      atRing atCap atHead atCount inside
  obtain ⟨headRef, countRef, _⟩ :=
    scan_matches_reference (mappedLive mapping ring) capacity.toNat head.toNat count.toNat inside
  rw [headRef] at endHead
  rw [countRef] at endCount
  exact ⟨steps, after, run, bound, frame, endPC, endHead, endCount, observed⟩

theorem scan_execution : ScanExecutionExpected := by
  intro mapping initial s base ring capacity head count g ram pc atRing atCap atHead atCount inside refHead refCount
  obtain ⟨steps, after, run, bound, frame, endPC, endHead, endCount, _⟩ :=
    scan_trace mapping initial s base ring capacity head count g ram pc atRing atCap atHead atCount inside
  exact ⟨steps, after, run, bound, frame, endPC, endHead, endCount⟩

end Quic.RingTidy.RISCV64
