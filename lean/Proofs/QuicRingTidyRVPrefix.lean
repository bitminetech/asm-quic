import Expected.QuicRingTidyRVPrefix
import Proofs.QuicRingTidyRV

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem retirePrefixLoad
    {mapping : LinuxMapping} {s : RAMMachine} {pc metadata off : Address}
    {half high : BitVec 16} (grant : PrefixLoadGrant mapping s pc metadata off half high)
    (encoded : isRVC half = true) (inst : instruction)
    (decodes : (encdec_compressed_backwards half).run s = .ok inst s)
    (imm : BitVec 12) (immediate : sign_extend (m := 64) imm = off)
    (dst : regidx) (dest : Register) (value : BitVec 64 → RegisterType dest)
    (distinct : dest ≠ .nextPC)
    (executeEq : executePrefix inst = execute_LOAD imm (r 10) dst false 8)
    (writes : ∀ data, (wX_bits dst data).run (prefixStage s pc) =
      .ok () (put (prefixStage s pc) dest (value data))) :
    (retireFetched executePrefix).run s =
      .ok true (prefixNext s pc dest (value (mappedBytes mapping (metadata + off) 8))) := by
  have fetched := fetch_from_mapping pc half high grant.atPC grant.pcAligned
    grant.compressed grant.executable
  simp only [encoded, if_true] at fetched
  obtain ⟨status, atStatus, mprv⟩ := grant.mstatus
  obtain ⟨mode, translation⟩ := grant.mode
  have read := registerWordRead (r 10) grant.source grant.unmasked status mode atStatus
    mprv grant.user translation grant.readable grant.dataAligned
  let stage := prefixStage s pc
  let data := mappedBytes mapping (metadata + off) 8
  have read' : (vmem_read (r 10) (sign_extend (m := 64) imm) 8 (.Load .Data)
      false false false).run stage = .ok (.Ok data) stage := by
    rw [immediate]
    exact read
  have effect : (executePrefix inst).run stage =
      .ok (.Retire_Success ()) (put stage dest (value data)) := by
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run stage = .ok () stage := rfl
    rw [executeEq]
    simp only [execute_LOAD, run_bind, width]
    erw [read']
    change (wX_bits dst (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run stage = _
    rw [signed_word]
    rw [run_bind, writes data]
    rfl
  have next : (put stage dest (value data)).regs.get? .nextPC = some (pc + 2#64) := by
    simp [stage, prefixStage, put, Std.ExtDHashMap.get?_insert, distinct]
  exact retire_compressed executePrefix half inst pc (pc + 2) grant.atPC fetched decodes effect next

theorem prefix_execution : PrefixExecutionExpected := by
  intro mapping s pc metadata s0 s1 grant0 grant1 grant2
  have step0 : (retireFetched executePrefix).run s = .ok true s0 :=
    retirePrefixLoad grant0 (by decide) _ (decode0 s grant0.compressed) 0 rfl
      (r 12) .x12 id (by decide) rfl (fun _ => rfl)
  have step1 : (retireFetched executePrefix).run s0 = .ok true s1 :=
    retirePrefixLoad grant1 (by decide) _ (decode1 s0 grant1.compressed) 8 rfl
      (r 13) .x13 id (by decide) rfl (fun _ => rfl)
  have step2 : (retireFetched executePrefix).run s1 =
      .ok true (PrefixState mapping s pc metadata) :=
    retirePrefixLoad grant2 (by decide) _ (decode2 s1 grant2.compressed) 16 rfl
      (r 14) .x14 id (by decide) rfl (fun _ => rfl)
  simp only [threeLoads, run_bind, step0, step1, step2, Bool.not_true, Bool.false_eq_true, if_false]

end Quic.RingTidy.RISCV64
