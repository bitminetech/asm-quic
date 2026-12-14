import Proofs.QuicCrxCompactRISCV64ScanLoop

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def validationTrace (l : Load .linuxRV) (s : Guest) :=
  startTrace l s ++ (headTrace l s ++
    if (firstChecks l s).2 = 56 then
      plain l.actualEntry 56 :: scanTrace l s 0 ((countWord l s).toNat - 1)
    else [])

theorem validate (entry : Entered machine l s) (small : (countWord l s).toNat ≤ 4)
    (pos : 0 < (countWord l s).toNat) :
    Scanned l s s.machine (validationTrace l s) (checkedEnd l s) := by
  have nz : countWord l s ≠ 0 := by intro z; rw [z] at pos; contradiction
  have beginRun := loadHeader entry small
  rw [if_neg nz] at beginRun
  obtain ⟨c, start, headerReady, _⟩ := beginRun
  obtain ⟨d, reads, hd⟩ := readFirst entry c headerReady
  have check := checkFirst entry d hd
  rw [validationTrace]
  apply prefixScan start
  obtain ⟨n,len⟩ : ∃ n, (countWord l s).toNat = n+1 := ⟨(countWord l s).toNat - 1, by omega⟩
  rw [checkedEnd, len, rangesGuardEnd]
  change Scanned l s c.cpu _
    (if (firstChecks l s).2 = 56 then scanLoopEnd (rangeWords l s) 0 (highWord l s 0) n else none)
  have pair := (firstSites (lowWord l s 0) (highWord l s 0) (takenWord l s)).2.2
  change (firstChecks l s).2 = 56 ∨ (firstChecks l s).2 = 300 at pair
  unfold HeadFollows at check
  rcases pair with good | bad
  · rw [if_pos good, if_pos good]
    rw [good] at check
    obtain ⟨e, test, goodHead⟩ := check
    obtain ⟨f,prepare,ready⟩ := scanStart entry e goodHead
    rw [len] at ready
    have rest := scanAll entry 0 n (by omega) f ready
    rw [Nat.add_sub_cancel]
    exact prefixScan (chainAppend reads test) (prefixScan prepare rest)
  · have reject : (firstChecks l s).2 ≠ 56 := by rw [bad];decide
    rw [if_neg reject, if_neg reject, List.append_nil]
    rw [bad] at check
    obtain ⟨e, test, invalid⟩ := check
    exact ⟨e,chainAppend reads test,invalid.toInitial⟩

theorem validationLength (l : Load .linuxRV) (s : Guest) (small : (countWord l s).toNat ≤ 4) :
    (validationTrace l s).length ≤ 38 := by
  have a := headBound l s
  have b := scanLength l s 0 ((countWord l s).toNat-1)
  have c : (startTrace l s).length = 7 := rfl
  unfold validationTrace
  split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

theorem validationSafe (entry : Entered machine l s) (small : (countWord l s).toNat ≤ 4)
    (pos : 0 < (countWord l s).toNat) :
    ∀ o ∈ validationTrace l s, Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  intro o mem
  simp only [validationTrace,List.mem_append] at mem
  rcases mem with before | head | rest
  · exact startSafe entry _ before
  · exact headSafe entry small pos _ head
  · split at rest
    · rcases List.mem_cons.mp rest with rfl | tail
      · exact idleSafe entry 56 (by decide +kernel)
      · exact scanSafe entry small 0 _ (by omega) o tail
    · contradiction

end Quic.CrxCompact.RISCV64
