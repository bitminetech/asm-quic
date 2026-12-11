import Expected.QuicOnAckARM64ReboundBody
import Proofs.QuicOnAckARM64Portable

namespace Quic.OnAck.ARM64.Rebound

open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem words_preserved : PreservedWords := by
  unfold PreservedWords
  constructor <;> decide +kernel

private theorem shiftAddress (base : Word) (site : Nat) :
    addr (base + 28#64) site = addr base (site + 28) := by
  simp only [addr, BitVec.ofNat_add]
  bv_omega

private theorem fetched_mapped_code (base oldBase : Word) (oldBytes newBytes : List (BitVec 32))
    {s t : Arm64.State} {events : List Event}
    (run : Fetched (Program.ofWords oldBase oldBytes) s events t) :
    Fetched (Program.ofWords base newBytes) s events t := by
  induction run with
  | done => exact .done _
  | next running fetch step rest ih => exact .next running fetch step ih

private theorem legacyFetched (base oldBase : Word) {s t : Arm64.State} {events : List Event}
    (run : Fetched (ARM64.program oldBase) s events t) : Fetched (program base) s events t :=
  fetched_mapped_code base oldBase _ _ run

private theorem portableFetched (base : Word) {s t : Arm64.State} {events : List Event}
    (run : Fetched (Portable.program base) s events t) : Fetched (program base) s events t :=
  fetched_mapped_code base base _ _ run

private theorem beforeRetirement {base : Word} {m : Memory} {site : Nat}
    (image : loadedBody base m) (start : 48 ≤ site) (finish : site < 456)
    (aligned : site % 4 = 0) (unchanged : site ∉ preRetirementChanges) :
    ARM64.code (base + 4#64) m site := by
  rw [ARM64.code, Portable.rebasedAddr]
  let i : Fin 114 := ⟨site / 4, by omega⟩
  have address : 4 * i.val = site := by dsimp [i]; omega
  have bytes := words_preserved.1 i (by dsimp [i]; omega) (by rwa [address])
  rw [address] at bytes
  have load := image ⟨i.val + 1, by omega⟩
  have shift : 4 * (i.val + 1) = site + 4 := by omega
  change code base m (4 * (i.val + 1)) at load
  rw [shift] at load
  obtain ⟨ok, permission, read⟩ := load
  exact ⟨ok, permission, read.trans bytes⟩

private theorem afterRetirement {base : Word} {m : Memory} {site : Nat}
    (image : loadedBody base m) (start : 468 ≤ site) (finish : site < 804)
    (aligned : site % 4 = 0) (unchanged : site ∉ postRetirementCalls) :
    ARM64.code (base + 28#64) m site := by
  rw [ARM64.code, shiftAddress]
  let i : Fin 201 := ⟨site / 4, by omega⟩
  have address : 4 * i.val = site := by dsimp [i]; omega
  have bytes := words_preserved.2 i (by dsimp [i]; omega) (by rwa [address])
  rw [address] at bytes
  have load := image ⟨i.val + 7, by omega⟩
  have shift : 4 * (i.val + 7) = site + 28 := by omega
  change code base m (4 * (i.val + 7)) at load
  rw [shift] at load
  obtain ⟨ok, permission, read⟩ := load
  exact ⟨ok, permission, read.trans bytes⟩

theorem fetched_entry_arguments : EntryArgumentsExpected := by
  intro base s ready pc image request
  have unchanged (j : Fin 5) : word (0x20 + 4 * j.val) = Portable.word (0x20 + 4 * j.val) := by
    have all : ∀ k : Fin 5, word (0x20 + 4 * k.val) = Portable.word (0x20 + 4 * k.val) := by
      decide +kernel
    exact all j
  have original (j : Fin 5) : Portable.code base s.mem (0x20 + 4 * j.val) := by
    obtain ⟨align, perm, read⟩ := image j
    exact ⟨align, perm, read.trans (unchanged j)⟩
  obtain ⟨t, events, run, post⟩ := Portable.fetched_entry_arguments base s ready pc original request
  exact ⟨t, events, portableFetched base run, post⟩

theorem fetched_record : RecordExpected := by
  intro base s ready pc image infoRead numberRead ranges
  have enter : s.pc = addr (base + 4#64) 0x148 := by rwa [Portable.rebasedAddr]
  obtain ⟨t, events, ran, done, mem, sp, exit, info, regs, pn, len⟩ :=
    fetched_record_match (base + 4#64) s ready enter
      (fun j => beforeRetirement image (by omega) (by omega) (by omega) (by simp [preRetirementChanges]; omega))
      (fun j => beforeRetirement image (by omega) (by omega) (by omega) (by simp [preRetirementChanges]; omega))
      (fun j => beforeRetirement image (by simp [recordSearch]; omega) (by simp [recordSearch]; omega)
        (by simp [recordSearch]) (by simp [preRetirementChanges, recordSearch]; omega))
      infoRead numberRead ranges
  refine ⟨t, events, legacyFetched base _ ran, done, mem, sp, ?_, info, regs, pn, len⟩
  rw [Portable.rebasedAddr] at exit
  cases h : recordMatches s <;> simpa [h] using exit

theorem fetched_rtt : RTTExpected := by
  intro base s ready pc image readable
  have enter : s.pc = addr (base + 28#64) 0x1d8 := by rwa [shiftAddress]
  obtain ⟨t, events, ran, done, mem, sp, exit, regs, sample, len⟩ :=
    fetched_rtt_guard (base + 28#64) s ready enter
      (fun j => afterRetirement image (by omega) (by omega) (by omega) (by simp [postRetirementCalls]; omega)) readable
  refine ⟨t, events, legacyFetched base _ ran, done, mem, sp, ?_, regs, sample, len⟩
  rw [shiftAddress] at exit
  by_cases eligible : rttEligible s <;> simpa [eligible] using exit

theorem fetched_empty : EmptyExpected := by
  intro base s firstHandshake ready pc image batch
  have enter : s.pc = addr (base + 28#64) 0x1d4 := by rwa [shiftAddress]
  obtain ⟨t, events, ran, done, exit, mem, sp, regs, len⟩ :=
    fetched_empty_batch (base + 28#64) s firstHandshake ready enter batch
      (fun j => afterRetirement image (by omega) (by omega) (by omega) (by simp [postRetirementCalls]; omega))
      (afterRetirement image (by decide) (by decide) (by decide) (by decide))
  refine ⟨t, events, legacyFetched base _ ran, done, ?_, mem, sp, regs, len⟩
  rw [shiftAddress] at exit
  cases firstHandshake <;> exact exit

private theorem oldHistoryMemory {base space ranges count row : Word} {fuel : Nat} {m : Memory}
    (memory : HistoryMemory base space ranges count fuel row m) :
    HistorySafe (base + 4#64) space ranges count fuel row m := by
  induction memory with
  | exhausted image =>
    exact .exhausted (beforeRetirement image (by decide) (by decide) (by decide) (by decide))
  | row image infoRead numberRead reads writes _ rest =>
    apply HistorySafe.row
      (fun j => beforeRetirement image (by omega) (by omega) (by omega) (by simp [preRetirementChanges]; omega))
      (fun j => beforeRetirement image (by simp [historySearch]; omega) (by simp [historySearch]; omega)
        (by simp [historySearch]) (by simp [preRetirementChanges, historySearch]; omega))
      (fun j => beforeRetirement image (by omega) (by omega) (by omega) (by simp [preRetirementChanges]; omega))
      infoRead numberRead reads ?_ rest
    intro same present
    obtain ⟨write, apart⟩ := writes same present
    refine ⟨write, ?_⟩
    intro j k hₖ l hₗ
    rw [Portable.rebasedAddr, show 0x108 + 4 * j.val + 4 = 0x10c + 4 * j.val from by omega]
    exact apart j k hₖ l hₗ

theorem fetched_history : HistoryExpected := by
  intro base s fuel ready pc count memory
  have enter : s.pc = addr (base + 4#64) 0xc0 := by rwa [Portable.rebasedAddr]
  obtain ⟨t, events, ran, exit, done, sp, mem, exhausted, rSpace, rRanges, rCount, len⟩ :=
    fetched_history_loop (base + 4#64) s fuel ready enter count (oldHistoryMemory memory)
  rw [Portable.rebasedAddr] at exit
  exact ⟨t, events, legacyFetched base _ ran, exit, done, sp, mem, exhausted, rSpace, rRanges, rCount, len⟩

end Quic.OnAck.ARM64.Rebound
