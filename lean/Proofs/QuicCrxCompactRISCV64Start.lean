import Proofs.QuicCrxCompactRISCV64CountResult

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

abbrev baseWord (l : Load .linuxRV) (s : Guest) :=
  word (liveByte s s.machine) (offset (key l s).space baseOffset)

abbrev takenWord (l : Load .linuxRV) (s : Guest) :=
  word (liveByte s s.machine) (offset (key l s).space takenOffset)

structure Initial (c : Cursor l s i) : Prop where
  unchanged : c.cpu.mem = s.machine.mem
  space : G.a0.get c.cpu = (key l s).space
  block : G.a1.get c.cpu = (key l s).block
  count : G.a2.get c.cpu = countWord l s
  base : G.a3.get c.cpu = baseWord l s
  taken : G.a4.get c.cpu = takenWord l s

theorem Initial.jump {c : Cursor l s i} (h : Initial c) (j : Nat) : Initial (c.jump j) := by
  constructor <;> simp only [Cursor.jumpMem, Cursor.jumpReg, h.unchanged, h.space, h.block,
    h.count, h.base, h.taken]

def startTrace (l : Load .linuxRV) (s : Guest) : List Observation :=
  [readAt l.actualEntry 0 (offset (key l s).space countOffset) 8,
   plain l.actualEntry 4, plain l.actualEntry 8,
   readAt l.actualEntry 12 (offset (key l s).space baseOffset) 8,
   readAt l.actualEntry 16 (offset (key l s).space takenOffset) 8,
   plain l.actualEntry 20, plain l.actualEntry 24]

theorem loadHeader (entry : Entered machine l s) (small : (countWord l s).toNat ≤ 4) :
    ∃ c : Cursor l s (if countWord l s = 0 then 92 else 28),
      Executes l s (startTrace l s) s.machine c.cpu ∧ Initial c ∧ G.a5.get c.cpu = 0 := by
  let init := Cursor.entry entry
  let c4 := init.write .a2 (countWord l s)
  let c8 := c4.write .t0 4
  let c12 := c8.jump 12
  let c16 := c12.write .a3 (baseWord l s)
  let c20 := c16.write .a4 (takenWord l s)
  let c24 := c20.write .a5 0
  let next := if countWord l s = 0 then 92 else 28
  have a : Executes l s [readAt l.actualEntry 0 (offset (key l s).space countOffset) 8] s.machine c4.cpu :=
    init.loadWord entry (by decide +kernel) .a0 .a2 416 _
      (by rw [entrySpace]; rfl) (metadataAt entry.2.1 2 (by decide)) rfl
  have b : Executes l s [plain l.actualEntry 4] c4.cpu c8.cpu :=
    c4.addi entry (by decide +kernel) none .t0 4 rfl
  have v4 : G.t0.get c8.cpu = 4 := c4.getWriteSelf _ _
  have count : G.a2.get c8.cpu = countWord l s :=
    (c4.getWriteOther .a2 .t0 4 (by decide)).trans (init.getWriteSelf _ _)
  have go : branchCond (G.t0.get c8.cpu) (G.a2.get c8.cpu) .BLTU = false := by
    rw [v4, count]
    simp [branchCond, Nat.not_lt.mpr small]
  have d : Executes l s [plain l.actualEntry 8] c8.cpu c12.cpu := by
    have h := c8.branch entry (by decide +kernel) 300 (by decide) (some .t0) (some .a2) 292
      .BLTU (.inr (.inl rfl)) (by change l.actualEntry + 8#64 + 292#64 = l.actualEntry + 300#64; bv_omega) rfl
    change Executes l s [plain l.actualEntry 8] c8.cpu
      (c8.jump (if branchCond (G.t0.get c8.cpu) (G.a2.get c8.cpu) .BLTU then 300 else 12)).cpu at h
    rw [if_neg (by simp [go])] at h
    exact h
  have sp : G.a0.get c12.cpu = (key l s).space := by
    simp (config := {decide := true}) only [c12, c8, c4, Cursor.jumpReg, Cursor.getWriteOther]
    exact entrySpace entry
  have e : Executes l s [readAt l.actualEntry 12 (offset (key l s).space baseOffset) 8] c12.cpu c16.cpu :=
    c12.loadWord entry (by decide +kernel) .a0 .a3 400 _
      (by rw [sp]; rfl) (metadataAt entry.2.1 0 (by decide)) rfl
  have f : Executes l s [readAt l.actualEntry 16 (offset (key l s).space takenOffset) 8] c16.cpu c20.cpu :=
    c16.loadWord entry (by decide +kernel) .a0 .a4 408 _
      (by rw [c12.getWriteOther .a0 .a3 _ (by decide), sp]; rfl) (metadataAt entry.2.1 1 (by decide)) rfl
  have g : Executes l s [plain l.actualEntry 20] c20.cpu c24.cpu :=
    c20.addi entry (by decide +kernel) none .a5 0 rfl
  have ready : Initial c24 := by
    constructor
    · rfl
    all_goals
      simp (config := {decide := true}) only [c24,c20,c16,c12,c8,c4,Cursor.getWriteSelf,
        Cursor.getWriteOther,Cursor.jumpReg]
    · exact entrySpace entry
    · exact entryBlock entry
  have last : Executes l s [plain l.actualEntry 24] c24.cpu (c24.jump next).cpu := by
    have h := c24.branch entry (by decide +kernel) 92 (by decide) (some .a2) none 68
      .BEQ (.inr (.inr (.inl rfl))) (by change l.actualEntry + 24#64 + 68#64 = l.actualEntry + 92#64; bv_omega) rfl
    change Executes l s [plain l.actualEntry 24] c24.cpu
      (c24.jump (if (G.a2.get c24.cpu == 0) = true then 92 else 28)).cpu at h
    have atNext : (if (G.a2.get c24.cpu == 0) = true then 92 else 28) = next := by
      simp [ready.count, next]
    rw [atNext] at h
    exact h
  exact ⟨c24.jump next, chainAppend a (chainAppend b (chainAppend d (chainAppend e
    (chainAppend f (chainAppend g last))))), ready.jump next,
    (c24.jumpReg next .a5).trans (c20.getWriteSelf _ _)⟩

theorem startSafe (entry : Entered machine l s) (o : Observation) (mem : o ∈ startTrace l s) :
    Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  have geo := entry.2.1
  simp [startTrace] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact countTraceSafe entry _ (by simp [countTrace])
  · exact idleSafe entry 4 (by decide +kernel)
  · exact idleSafe entry 8 (by decide +kernel)
  · refine ⟨rfl, fetchFits entry 12 (by decide +kernel), ?_⟩
    intro e h
    simp only [readAt, List.mem_singleton] at h
    subst e
    have inside := offsetFits (header (key l s)) (headerValid geo) 0 8
      (by change 8 ≤ 24; decide) (by decide) .read
    exact .inl (by simpa only [header, offsetZero] using inside)
  · refine ⟨rfl, fetchFits entry 16 (by decide +kernel), ?_⟩
    intro e h
    simp only [readAt, List.mem_singleton] at h
    subst e
    have inside := offsetFits (header (key l s)) (headerValid geo) 8 8
      (by change 16 ≤ 24; decide) (by decide) .read
    change FitsLive _ ⟨.read, offset (offset (key l s).space baseOffset) 8, 8⟩ at inside
    rw [offsetAdd] at inside
    exact .inl inside
  · exact idleSafe entry 20 (by decide +kernel)
  · exact idleSafe entry 24 (by decide +kernel)

end Quic.CrxCompact.RISCV64
