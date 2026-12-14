import Proofs.QuicCrxCompactRISCV64Empty

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem Cursor.branchAt (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (j : Nat) (even : j % 2 = 0) (lhs rhs : Option G) (imm : BitVec 13) (op : bop)
    (which : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (target : offset l.actualEntry i + sign_extend (m := 64) imm = offset l.actualEntry j)
    (dec : decodedAt i = .BTYPE (imm,srcIndex rhs,srcIndex lhs,op))
    (n : Nat) (dest : (if branchCond (srcValue c.cpu lhs) (srcValue c.cpu rhs) op
      then j else i+4) = n) :
    Executes l s [plain l.actualEntry i] c.cpu (c.jump n).cpu := by
  have a := c.branch entry site j even lhs rhs imm op which target dec
  rw [dest] at a
  exact a

def slot (l : Load .linuxRV) (s : Guest) (n : Nat) := slotAt (key l s).space n

def lowWord (l : Load .linuxRV) (s : Guest) (n : Nat) :=
  word (liveByte s s.machine) (slot l s n)

def highWord (l : Load .linuxRV) (s : Guest) (n : Nat) :=
  word (liveByte s s.machine) (offset (slot l s n) 8)

theorem lowMetadata (entry : Entered machine l s) (n : Nat) (small : n < 4) :
    MetadataWord (key l s) (slot l s n) := by
  have h := metadataAt entry.2.1 (3+2*n) (by omega)
  rw [show 400+8*(3+2*n) = rangesOffset+16*n by unfold rangesOffset; omega] at h
  exact h

theorem highMetadata (entry : Entered machine l s) (n : Nat) (small : n < 4) :
    MetadataWord (key l s) (offset (slot l s n) 8) := by
  have h := metadataAt entry.2.1 (4+2*n) (by omega)
  rw [show 400+8*(4+2*n) = rangesOffset+16*n+8 by unfold rangesOffset; omega, ← offsetAdd] at h
  exact h

theorem Initial.live {c : Cursor l s i} (h : Initial c) :
    liveByte s c.cpu = liveByte s s.machine := by
  funext a
  simp only [liveByte, h.unchanged]

structure Head (c : Cursor l s i) : Prop extends AtEnd c (highWord l s 0) where
  ptr : G.a6.get c.cpu = slot l s 0
  low : G.t0.get c.cpu = lowWord l s 0

theorem Head.jump {c : Cursor l s i} (h : Head c) (j : Nat) : Head (c.jump j) :=
  ⟨h.toAtEnd.jump _, (c.jumpReg _ _).trans h.ptr, (c.jumpReg _ _).trans h.low⟩

def firstReads (l : Load .linuxRV) (s : Guest) : List Observation :=
  [plain l.actualEntry 28, readAt l.actualEntry 32 (slot l s 0) 8,
    readAt l.actualEntry 36 (offset (slot l s 0) 8) 8]

theorem readFirst (entry : Entered machine l s) (c : Cursor l s 28) (ready : Initial c) :
    ∃ t : Cursor l s 40, Executes l s (firstReads l s) c.cpu t.cpu ∧ Head t := by
  let d := c.write .a6 (slot l s 0)
  let e := d.write .t0 (lowWord l s 0)
  let f := e.write .a5 (highWord l s 0)
  have a : Executes l s [plain l.actualEntry 28] c.cpu d.cpu := by
    have x := c.addi entry (by decide +kernel) (some .a0) .a6 424 rfl
    simp only [srcValue, ready.space] at x
    exact x
  have ptr : G.a6.get d.cpu = slot l s 0 := c.getWriteSelf _ _
  have memory : liveByte s d.cpu = liveByte s s.machine := ready.live
  have b := d.loadWord entry (by decide +kernel) .a6 .t0 0 (slot l s 0)
    (by rw [ptr]; exact BitVec.add_zero _) (lowMetadata entry 0 (by decide)) rfl
  rw [memory] at b
  have read := e.loadWord entry (by decide +kernel) .a6 .a5 8 (offset (slot l s 0) 8)
    (by rw [d.getWriteOther .a6 .t0 _ (by decide), ptr]; rfl) (highMetadata entry 0 (by decide)) rfl
  rw [show liveByte s e.cpu = liveByte s s.machine from ready.live] at read
  refine ⟨f, chainAppend a (chainAppend b read), ⟨⟨⟨ready.unchanged, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  all_goals
    simp (config := {decide := true}) only [f,e,d,Cursor.getWriteSelf,Cursor.getWriteOther,
      ready.space,ready.block,ready.count,ready.base,ready.taken]

end Quic.CrxCompact.RISCV64
