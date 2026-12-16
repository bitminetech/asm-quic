import Proofs.RISCV64ResidentWord
import Proofs.QuicActionRISCV64Trace

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def width (n : Nat) : Nat := if isRVC (halfword n) then 2 else 4

variable {l : Load .linuxRV} {x : Guest} {s t u : RAMMachine}

theorem codeAligned (base : Address) (align : base.toNat % 4 = 0) (off : Nat)
    (even : off % 2 = 0) : Sail.BitVec.access (address base off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fetchRetire (e : Entry l x) (frame : ResidentFrame x.footprint x.machine s)
    (n : Nat) (hn : n ∈ offsets) (pc : s.regs.get? .PC = some (address l.actualEntry n)) :
    fetchDecode.run s = .ok (some (width n, op n)) s ∧
    (retireFetched executeInstruction).run s = (retireDecoded executeInstruction (width n) (op n)).run s := by
  have even : n % 2 = 0 := by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  have zca := zca_of_frame frame.protectedFrame e.misa
  have landing := landing_disabled_of_frame frame.protectedFrame e.misa e.senvcfg e.menvcfg e.user
  have f := fetch_from_mapping _ _ _ pc (codeAligned _ e.align n even) zca
    (initialFetchGranules_to_fetchGranules (e.fetch s frame n hn))
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (fetch ()).run s = .ok (.F_Base (halfword 2 ++ halfword 0)) s at f
    have d := decode0 s landing
    change (encdec_backwards (halfword 2 ++ halfword 0)).run s = .ok (op 0) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_Base (halfword 6 ++ halfword 4)) s at f
    have d := decode4 s landing
    change (encdec_backwards (halfword 6 ++ halfword 4)).run s = .ok (op 4) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_Base (halfword 10 ++ halfword 8)) s at f
    have d := decode8 s landing
    change (encdec_backwards (halfword 10 ++ halfword 8)).run s = .ok (op 8) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_Base (halfword 14 ++ halfword 12)) s at f
    have d := decode12 s landing
    change (encdec_backwards (halfword 14 ++ halfword 12)).run s = .ok (op 12) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 16)) s at f
    have d := decode16 s zca
    change (encdec_compressed_backwards (halfword 16)).run s = .ok (op 16) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_Base (halfword 20 ++ halfword 18)) s at f
    have d := decode18 s landing
    change (encdec_backwards (halfword 20 ++ halfword 18)).run s = .ok (op 18) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 22)) s at f
    have d := decode22 s zca
    change (encdec_compressed_backwards (halfword 22)).run s = .ok (op 22) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_Base (halfword 26 ++ halfword 24)) s at f
    have d := decode24 s landing
    change (encdec_backwards (halfword 26 ++ halfword 24)).run s = .ok (op 24) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 28)) s at f
    have d := decode28 s zca
    change (encdec_compressed_backwards (halfword 28)).run s = .ok (op 28) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 30)) s at f
    have d := decode30 s zca
    change (encdec_compressed_backwards (halfword 30)).run s = .ok (op 30) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 32)) s at f
    have d := decode32 s zca
    change (encdec_compressed_backwards (halfword 32)).run s = .ok (op 32) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 34)) s at f
    have d := decode34 s zca
    change (encdec_compressed_backwards (halfword 34)).run s = .ok (op 34) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 36)) s at f
    have d := decode36 s zca
    change (encdec_compressed_backwards (halfword 36)).run s = .ok (op 36) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 38)) s at f
    have d := decode38 s zca
    change (encdec_compressed_backwards (halfword 38)).run s = .ok (op 38) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_Base (halfword 42 ++ halfword 40)) s at f
    have d := decode40 s landing
    change (encdec_backwards (halfword 42 ++ halfword 40)).run s = .ok (op 40) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 44)) s at f
    have d := decode44 s zca
    change (encdec_compressed_backwards (halfword 44)).run s = .ok (op 44) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 46)) s at f
    have d := decode46 s zca
    change (encdec_compressed_backwards (halfword 46)).run s = .ok (op 46) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 48)) s at f
    have d := decode48 s zca
    change (encdec_compressed_backwards (halfword 48)).run s = .ok (op 48) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_Base (halfword 52 ++ halfword 50)) s at f
    have d := decode50 s landing
    change (encdec_backwards (halfword 52 ++ halfword 50)).run s = .ok (op 50) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_Base (halfword 56 ++ halfword 54)) s at f
    have d := decode54 s landing
    change (encdec_backwards (halfword 56 ++ halfword 54)).run s = .ok (op 54) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 58)) s at f
    have d := decode58 s zca
    change (encdec_compressed_backwards (halfword 58)).run s = .ok (op 58) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 60)) s at f
    have d := decode60 s zca
    change (encdec_compressed_backwards (halfword 60)).run s = .ok (op 60) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 62)) s at f
    have d := decode62 s zca
    change (encdec_compressed_backwards (halfword 62)).run s = .ok (op 62) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
  · change (fetch ()).run s = .ok (.F_RVC (halfword 64)) s at f
    have d := decode64 s zca
    change (encdec_compressed_backwards (halfword 64)).run s = .ok (op 64) s at d
    simp only [fetchDecode, retireFetched, run_bind, f, d, run_pure]
    exact ⟨rfl, rfl⟩
end Quic.Action.RISCV64
