import Proofs.QuicCrxCompactRISCV64ShiftHead

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def shiftNextTrace (b p : Word) : List Observation :=
  [plain b 208,readAt b 212 p 8,readAt b 216 (offset p 8) 8,
    plain b 220,plain b 224,writeAt b 228 p 8,writeAt b 232 (offset p 8) 8,plain b 236]

theorem shiftNext (entry : Entered machine l s) (c : Cursor l s 208) (h : Shifting c i n)
    (small : i+1 < 4) :
    ∃ t : Cursor l s 200, Executes l s (shiftNextTrace l.actualEntry (slot l s (i+1))) c.cpu t.cpu ∧
      Shifting t (i+1) n ∧ liveByte s t.cpu =
        shiftPair (liveByte s c.cpu) (slot l s (i+1)) (takenWord l s) false := by
  let p := slot l s (i+1)
  let lo := word (liveByte s c.cpu) p
  let hi := word (liveByte s c.cpu) (offset p 8)
  let d := c.write .a6 p
  let e := d.write .t0 lo
  let f := e.write .t1 hi
  let g := f.write .t0 (lo - takenWord l s)
  let j := g.write .t1 (hi - takenWord l s)
  let k := j.store entry p (lo - takenWord l s) (lowMetadata entry _ small)
  let q := k.store entry (offset p 8) (hi - takenWord l s) (highMetadata entry _ small)
  have a : Executes l s [plain l.actualEntry 208] c.cpu d.cpu := by
    have x := c.addi entry (by decide +kernel) (some .a6) .a6 16 rfl
    change Executes l s [plain l.actualEntry 208] c.cpu (c.write .a6 (offset (G.a6.get c.cpu) 16)).cpu at x
    rw [h.pointer,slot,←slotSucc] at x
    exact x
  have ptr : G.a6.get d.cpu = p := c.getWriteSelf _ _
  have r1 := d.loadWord entry (by decide +kernel) .a6 .t0 0 p
    (by rw [ptr];exact BitVec.add_zero _) (lowMetadata entry _ small) rfl
  have r2 := e.loadWord entry (by decide +kernel) .a6 .t1 8 (offset p 8)
    (by rw [d.getWriteOther .a6 .t0 _ (by decide),ptr];rfl) (highMetadata entry _ small) rfl
  have subLo : Executes l s [plain l.actualEntry 220] f.cpu g.cpu := by
    have x := f.bin entry (by decide +kernel) .t0 .a4 .t0 true rfl
    simp (config := {decide := true}) only [if_true,f,e,d,Cursor.getWriteSelf,Cursor.getWriteOther,h.taken] at x
    exact x
  have subHi : Executes l s [plain l.actualEntry 224] g.cpu j.cpu := by
    have x := g.bin entry (by decide +kernel) .t1 .a4 .t1 true rfl
    simp (config := {decide := true}) only [if_true,g,f,e,d,Cursor.getWriteSelf,Cursor.getWriteOther,h.taken] at x
    exact x
  have base : G.a6.get j.cpu = p := by
    simp (config := {decide := true}) only [j,g,f,e,Cursor.getWriteOther,ptr]
  have w1 := j.storeStepAt entry (by decide +kernel) (some .t0) .a6 0 p (lo - takenWord l s)
    (by rw [base];exact BitVec.add_zero _) (lowMetadata entry _ small)
    ((g.getWriteOther .t0 .t1 _ (by decide)).trans (f.getWriteSelf _ _)) rfl
  have w2 := k.storeStepAt entry (by decide +kernel) (some .t1) .a6 8 (offset p 8) (hi - takenWord l s)
    (by rw [show G.a6.get k.cpu = p from (j.storeGet _ _ _ _ _).trans base];rfl)
    (highMetadata entry _ small) ((j.storeGet _ _ _ _ _).trans (g.getWriteSelf _ _)) rfl
  have back := q.direct entry (by decide +kernel) 200 (by decide) (-36)
    (by change l.actualEntry + 236#64 + (-36#64) = l.actualEntry + 200#64;bv_omega) rfl
  refine ⟨q.jump 200,chainAppend a (chainAppend r1 (chainAppend r2 (chainAppend subLo
    (chainAppend subHi (chainAppend w1 (chainAppend w2 back)))))),⟨⟨?_,?_,?_⟩,?_,?_⟩,?_⟩
  all_goals
    simp (config := {decide := true}) only [Cursor.jumpReg,Cursor.liveJump,q,k,j,g,f,e,d,
      Cursor.storeGet,Cursor.storeBytes,Cursor.getWriteSelf,Cursor.getWriteOther,Cursor.liveWrite,
      h.space,h.count,h.taken,h.counter,shiftPair,if_false,lo,hi,p] <;> rfl

end Quic.CrxCompact.RISCV64
