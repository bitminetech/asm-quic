import Proofs.QuicCrxCompactTable
import Proofs.QuicCrxCompactRISCV64CopySafe

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

structure Shifting (c : Cursor l s i) (index remaining : Nat) : Prop extends Stable c where
  pointer : G.a6.get c.cpu = slot l s index
  counter : G.a7.get c.cpu = BitVec.ofNat 64 remaining

def shiftHeadTrace (b space : Word) : List Observation :=
  let p := slotAt space 0
  [plain b 176, plain b 180, readAt b 184 (offset p 8) 8,
    plain b 188,writeAt b 192 p 8,writeAt b 196 (offset p 8) 8]

theorem shiftHead (entry : Entered machine l s) (c : Cursor l s 176) (h : Stable c) :
    ∃ t : Cursor l s 200, Executes l s (shiftHeadTrace l.actualEntry (key l s).space) c.cpu t.cpu ∧
      Shifting t 0 (countWord l s).toNat ∧ liveByte s t.cpu =
        shiftPair (liveByte s c.cpu) (slot l s 0) (takenWord l s) true := by
  let p := slot l s 0
  let hi := word (liveByte s c.cpu) (offset p 8)
  let d := c.write .a6 p
  let e := d.write .a7 (countWord l s)
  let f := e.write .t1 hi
  let g := f.write .t1 (hi - takenWord l s)
  let j := g.store entry p 0 (lowMetadata entry 0 (by decide))
  let k := j.store entry (offset p 8) (hi - takenWord l s) (highMetadata entry 0 (by decide))
  have a : Executes l s [plain l.actualEntry 176] c.cpu d.cpu := by
    have x := c.addi entry (by decide +kernel) (some .a0) .a6 424 rfl
    simp only [srcValue,h.space] at x
    exact x
  have b : Executes l s [plain l.actualEntry 180] d.cpu e.cpu := by
    have x := d.addi entry (by decide +kernel) (some .a2) .a7 0 rfl
    change Executes l s [plain l.actualEntry 180] d.cpu (d.write .a7 (G.a2.get d.cpu + 0#64)).cpu at x
    rw [c.getWriteOther .a2 .a6 _ (by decide),h.count,BitVec.add_zero] at x
    exact x
  have ptr : G.a6.get e.cpu = p := (d.getWriteOther .a6 .a7 _ (by decide)).trans (c.getWriteSelf _ _)
  have read := e.loadWord entry (by decide +kernel) .a6 .t1 8 (offset p 8)
    (by rw [ptr];rfl) (highMetadata entry 0 (by decide)) rfl
  have diff : Executes l s [plain l.actualEntry 188] f.cpu g.cpu := by
    have x := f.bin entry (by decide +kernel) .t1 .a4 .t1 true rfl
    simp (config := {decide := true}) only [if_true,f,e,d,Cursor.getWriteSelf,Cursor.getWriteOther,
      h.taken] at x
    exact x
  have base : G.a6.get g.cpu = p := (f.getWriteOther .a6 .t1 _ (by decide)).trans
    ((e.getWriteOther .a6 .t1 _ (by decide)).trans ptr)
  have zero := g.storeStepAt entry (by decide +kernel) none .a6 0 p 0
    (by rw [base];exact BitVec.add_zero _) (lowMetadata entry 0 (by decide)) rfl rfl
  have putHi := j.storeStepAt entry (by decide +kernel) (some .t1) .a6 8 (offset p 8)
    (hi - takenWord l s) (by rw [show G.a6.get j.cpu = p from (g.storeGet _ _ _ _ _).trans base];rfl)
    (highMetadata entry 0 (by decide)) ((g.storeGet _ _ _ _ _).trans (f.getWriteSelf _ _)) rfl
  refine ⟨k,chainAppend a (chainAppend b (chainAppend read (chainAppend diff (chainAppend zero putHi)))),
    ⟨⟨?_,?_,?_⟩,?_,?_⟩,?_⟩
  all_goals
    simp (config := {decide := true}) only [k,j,g,f,e,d,Cursor.storeGet,Cursor.storeBytes,
      Cursor.getWriteSelf,Cursor.getWriteOther,Cursor.liveWrite,h.space,h.count,h.taken,
      shiftPair,if_true,hi,p,BitVec.ofNat_toNat] <;> rfl

end Quic.CrxCompact.RISCV64
