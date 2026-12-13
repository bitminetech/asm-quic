import Proofs.QuicCrxCompactRISCV64Cursor

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem entrySpace (entry : Entered machine l s) :
    G.a0.get (Cursor.entry entry).cpu = (key l s).space := by
  simp [G.get, G.reg, Cursor.entry, key, reg]
  cases s.machine.regs.get? Register.x10 <;> rfl

theorem entryBlock (entry : Entered machine l s) :
    G.a1.get (Cursor.entry entry).cpu = (key l s).block := by
  simp [G.get, G.reg, Cursor.entry, key, reg]
  cases s.machine.regs.get? Register.x11 <;> rfl

abbrev countWord (l : Load .linuxRV) (s : Guest) : Word :=
  word (liveByte s s.machine) (offset (key l s).space countOffset)

def countTrace (l : Load .linuxRV) (s : Guest) : List Observation :=
  [readAt l.actualEntry 0 (offset (key l s).space countOffset) 8,
    plain l.actualEntry 4, plain l.actualEntry 8, plain l.actualEntry 300, plain l.actualEntry 304]

theorem finishStatus (c : Cursor l s i) (entry : Entered machine l s) (v : BitVec 12)
    (site : i ∈ offsets) (nextSite : i+4 ∈ offsets)
    (first : decodedAt i = .ITYPE (v,r 0,r 10,.ADDI))
    (last : decodedAt (i+4) = .JALR (0,r 1,r 0)) :
    ∃ t, Executes l s [plain l.actualEntry i, plain l.actualEntry (i+4)] c.cpu t ∧
      machine.complete l (withMachine s t) ∧ machine.abi l s (withMachine s t) ∧
      machine.status (withMachine s t) = sign_extend (m := 64) v ∧ t.mem = c.cpu.mem := by
  let next := c.write .a0 (sign_extend (m := 64) v)
  have a : Executes l s [plain l.actualEntry i] c.cpu next.cpu := by
    have h := c.addi entry site none .a0 v first
    change Executes l s [plain l.actualEntry i] c.cpu (c.write .a0 (0#64 + sign_extend v)).cpu at h
    rw [BitVec.zero_add] at h
    exact h
  let t := jumpTo next.cpu (resume l)
  have b := next.ret entry nextSite last
  have frame := jumpFrame next.frame (resume l)
  refine ⟨t, chainAppend a b, frame.pc, ⟨frame.pc, frame.frame, next.shell, rfl⟩, ?_, rfl⟩
  change reg t .x10 = _
  unfold reg t
  rw [frame.kept .x10 (by decide) (by decide)]
  have val := c.getWriteSelf .a0 (sign_extend (m := 64) v)
  change ((next.cpu.regs.get? Register.x10).map (cast G.a0.width)).getD 0 = _ at val
  cases h : next.cpu.regs.get? Register.x10 with
  | none => simpa [h] using val
  | some x => simpa [h] using val

theorem countReject (entry : Entered machine l s) (over : 4 < (countWord l s).toNat) :
    ∃ t, Executes l s (countTrace l s) s.machine t ∧
      machine.complete l (withMachine s t) ∧ machine.abi l s (withMachine s t) ∧
      machine.status (withMachine s t) = 2 ∧ t.mem = s.machine.mem := by
  let init := Cursor.entry entry
  let c4 := init.write .a2 (countWord l s)
  let c8 := c4.write .t0 4
  let c300 := c8.jump 300
  let loc := offset (key l s).space countOffset
  have a : Executes l s [readAt l.actualEntry 0 loc 8] s.machine c4.cpu :=
    init.loadWord entry (by decide +kernel) .a0 .a2 416 loc
      (by rw [entrySpace]; rfl) (metadataAt entry.2.1 2 (by decide)) rfl
  have b : Executes l s [plain l.actualEntry 4] c4.cpu c8.cpu :=
    c4.addi entry (by decide +kernel) none .t0 4 rfl
  have v4 : G.t0.get c8.cpu = 4 := c4.getWriteSelf _ _
  have count : G.a2.get c8.cpu = countWord l s :=
    (c4.getWriteOther .a2 .t0 4 (by decide)).trans (init.getWriteSelf _ _)
  have go : branchCond (G.t0.get c8.cpu) (G.a2.get c8.cpu) .BLTU = true := by
    rw [v4, count]
    simpa [branchCond, BitVec.ult] using over
  have c : Executes l s [plain l.actualEntry 8] c8.cpu c300.cpu := by
    have h := c8.branch entry (by decide +kernel) 300 (by decide) (some .t0) (some .a2) 292
        .BLTU (.inr (.inl rfl)) (by change l.actualEntry + 8#64 + 292#64 = l.actualEntry + 300#64; bv_omega) rfl
    change Executes l s [plain l.actualEntry 8] c8.cpu
      (c8.jump (if branchCond (G.t0.get c8.cpu) (G.a2.get c8.cpu) .BLTU then 300 else 12)).cpu at h
    rw [if_pos go] at h
    exact h
  obtain ⟨t, d, ready, abi, status, mem⟩ :=
    finishStatus c300 entry 2 (by decide +kernel) (by decide +kernel) rfl rfl
  exact ⟨t, chainAppend a (chainAppend b (chainAppend c d)), ready, abi, status, mem⟩

end Quic.CrxCompact.RISCV64
