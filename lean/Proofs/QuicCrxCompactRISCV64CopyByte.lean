import Proofs.QuicCrxCompactRISCV64Byte

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

structure Stable (c : Cursor l s i) : Prop where
  space : G.a0.get c.cpu = (key l s).space
  count : G.a2.get c.cpu = countWord l s
  taken : G.a4.get c.cpu = takenWord l s

structure Copying (c : Cursor l s i) (src dst : Word) (len : Nat) : Prop extends Stable c where
  fromPtr : G.a6.get c.cpu = src
  toPtr : G.a1.get c.cpu = dst
  left : G.a5.get c.cpu = BitVec.ofNat 64 len

@[simp] theorem Cursor.liveJump (c : Cursor l s i) (j : Nat) :
    liveByte s (c.jump j).cpu = liveByte s c.cpu := rfl

@[simp] theorem Cursor.liveWrite (c : Cursor l s i) (g : G) (v : Word) :
    liveByte s (c.write g v).cpu = liveByte s c.cpu := rfl

theorem Copying.jump {c : Cursor l s i} (h : Copying c src dst len) (j : Nat) :
    Copying (c.jump j) src dst len := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [Cursor.jumpReg,h.space,h.count,h.taken,h.fromPtr,h.toPtr,h.left]

def byteTrace (b src dst : Word) :=
  [plain b 148,readAt b 152 src 1,writeAt b 156 dst 1,plain b 160,plain b 164,
    plain b 168,plain b 172]

theorem copyByte (entry : Entered machine l s) (c : Cursor l s 148) (h : Copying c src dst (n+1))
    (small : n < 4080) (fromIn : (blockLoan (key l s)).Contains src)
    (toIn : (blockLoan (key l s)).Contains dst) :
    ∃ t : Cursor l s 148, Executes l s (byteTrace l.actualEntry src dst) c.cpu t.cpu ∧
      Copying t (offset src 1) (offset dst 1) n ∧
      liveByte s t.cpu = putByte (liveByte s c.cpu) dst (liveByte s c.cpu src) := by
  have nz : G.a5.get c.cpu ≠ 0 := by
    rw [h.left]
    intro z
    have ne := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at ne
    change n+1 = 0 at ne
    omega
  have a := c.branchAt entry (by decide +kernel) 176 (by decide) (some .a5) none 28 .BEQ
    (.inr (.inr (.inl rfl))) (by change l.actualEntry + 148#64 + 28#64 = l.actualEntry + 176#64;bv_omega)
    rfl 152 (by simp only [srcValue,branchCond,beq_iff_eq,nz,if_false])
  let d := c.jump 152
  have hd : Copying d src dst (n+1) := h.jump _
  let v := liveByte s c.cpu src
  let e := d.write .t0 (v.setWidth 64)
  have b := readPayload entry d src hd.fromPtr fromIn
  have toDst : G.a1.get e.cpu = dst := (d.getWriteOther .a1 .t0 _ (by decide)).trans hd.toPtr
  let f := e.saveByte entry dst v toIn
  have write : Executes l s [writeAt l.actualEntry 156 dst 1] e.cpu f.cpu := by
    have w := writePayload entry e dst toDst toIn
    have data : (G.t0.get e.cpu).truncate 8 = v := by
      rw [show G.t0.get e.cpu = v.setWidth 64 from d.getWriteSelf _ _]
      simp [BitVec.truncate]
    rw [data] at w
    exact w
  let g := f.write .a6 (offset src 1)
  let j := g.write .a1 (offset dst 1)
  let k := j.write .a5 (BitVec.ofNat 64 n)
  have incSrc : Executes l s [plain l.actualEntry 160] f.cpu g.cpu := by
    have step := f.addi entry (by decide +kernel) (some .a6) .a6 1 rfl
    have ptr : G.a6.get f.cpu = src :=
      (e.saveGet _ _ _ _ _).trans ((d.getWriteOther .a6 .t0 _ (by decide)).trans hd.fromPtr)
    simp only [srcValue,ptr] at step
    exact step
  have incDst : Executes l s [plain l.actualEntry 164] g.cpu j.cpu := by
    have step := g.addi entry (by decide +kernel) (some .a1) .a1 1 rfl
    have ptr : G.a1.get g.cpu = dst :=
      (f.getWriteOther .a1 .a6 _ (by decide)).trans ((e.saveGet _ _ _ _ _).trans toDst)
    simp only [srcValue,ptr] at step
    exact step
  have dec : Executes l s [plain l.actualEntry 168] j.cpu k.cpu := by
    have step := j.addi entry (by decide +kernel) (some .a5) .a5 (-1) rfl
    change Executes l s [plain l.actualEntry 168] j.cpu
      (j.write .a5 (G.a5.get j.cpu + (-1#64))).cpu at step
    have subtract : G.a5.get j.cpu + (-1#64) = BitVec.ofNat 64 n := by
      simp (config := {decide := true}) only [j,g,f,e,Cursor.getWriteOther,Cursor.saveGet,hd.left,
        BitVec.ofNat_add]
      bv_omega
    rw [subtract] at step
    exact step
  have back := k.direct entry (by decide +kernel) 148 (by decide) (-24)
    (by change l.actualEntry + 172#64 + (-24#64) = l.actualEntry + 148#64;bv_omega) rfl
  refine ⟨k.jump 148,chainAppend a (chainAppend b (chainAppend write (chainAppend incSrc
    (chainAppend incDst (chainAppend dec back))))),⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  all_goals
    simp (config := {decide := true}) only [Cursor.jumpReg,Cursor.liveJump,k,j,g,f,e,d,Cursor.saveGet,
      Cursor.getWriteSelf,Cursor.getWriteOther,Cursor.saveBytes,Cursor.liveWrite,h.space,h.count,h.taken,v]

end Quic.CrxCompact.RISCV64
