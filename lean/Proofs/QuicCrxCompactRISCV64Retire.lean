import Proofs.QuicCrxCompactRISCV64ShiftCounter

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def retireCheck (b space : Word) :=
  [readAt b 240 (offset (slotAt space 0) 8) 8,plain b 244]

def retirePC (l : Load .linuxRV) (s : Guest) (m : Bytes) :=
  if shouldRetire (key l s).space m then 248 else 308

theorem checkRetire (entry : Entered machine l s) (c : Cursor l s 240) (h : Stable c) :
    ∃ t : Cursor l s (retirePC l s (liveByte s c.cpu)),
      Executes l s (retireCheck l.actualEntry (key l s).space) c.cpu t.cpu ∧
        Stable t ∧ liveByte s t.cpu = liveByte s c.cpu := by
  let endPtr := offset (slot l s 0) 8
  let value := word (liveByte s c.cpu) endPtr
  let d := c.write .t1 value
  have a := c.loadWord entry (by decide +kernel) .a0 .t1 432 endPtr
    (by rw [h.space];unfold endPtr slot slotAt;rw [offsetAdd];rfl) (highMetadata entry 0 (by decide)) rfl
  have read : G.t1.get d.cpu = value := c.getWriteSelf _ _
  let next := retirePC l s (liveByte s c.cpu)
  have b := d.branchAt entry (by decide +kernel) 308 (by decide) (some .t1) none 64 .BNE
    (.inr (.inr (.inr rfl))) (by change l.actualEntry + 244#64 + 64#64 = l.actualEntry + 308#64;bv_omega)
    rfl next (by
      have agree : shouldRetire (key l s).space (liveByte s c.cpu) ↔ value = 0 := Iff.rfl
      by_cases z : value = 0
      · simp only [srcValue,branchCond,read,z,next,retirePC,if_pos (agree.mpr z)];rfl
      · simp [srcValue,branchCond,read,next,retirePC,if_neg (mt agree.mp z)]
        exact z)
  refine ⟨d.jump next,chainAppend a b,⟨?_,?_,?_⟩,rfl⟩
  all_goals simp (config := {decide := true}) only [d,Cursor.jumpReg,Cursor.getWriteOther,
    h.space,h.count,h.taken]

structure Sliding (c : Cursor l s i) (index remaining : Nat) : Prop where
  pointer : G.a6.get c.cpu = slot l s index
  counter : G.a2.get c.cpu = BitVec.ofNat 64 remaining

def retireTrace (b space : Word) :=
  [plain b 248,writeAt b 252 (offset space countOffset) 8,plain b 256]

theorem retire (entry : Entered machine l s) (c : Cursor l s 248) (h : Stable c)
    (size : (countWord l s).toNat = n+1) :
    ∃ t : Cursor l s 260, Executes l s (retireTrace l.actualEntry (key l s).space) c.cpu t.cpu ∧
      Sliding t 0 n ∧ liveByte s t.cpu = encodeWord (liveByte s c.cpu)
        (offset (key l s).space countOffset) (BitVec.ofNat 64 n) := by
  let v := BitVec.ofNat 64 n
  let p := offset (key l s).space countOffset
  let d := c.write .a2 v
  let e := d.store entry p v (metadataAt entry.2.1 2 (by decide))
  let f := e.write .a6 (slot l s 0)
  have a : Executes l s [plain l.actualEntry 248] c.cpu d.cpu := by
    have x := c.addi entry (by decide +kernel) (some .a2) .a2 (-1) rfl
    change Executes l s [plain l.actualEntry 248] c.cpu
      (c.write .a2 (G.a2.get c.cpu + (-1#64))).cpu at x
    have prev : countWord l s = BitVec.ofNat 64 (n+1) := by
      rw [←size, BitVec.ofNat_toNat];rfl
    have dec : G.a2.get c.cpu + (-1#64) = v := by
      rw [h.count,prev,BitVec.ofNat_add]
      unfold v
      bv_omega
    rw [dec] at x
    exact x
  have ptr : G.a0.get d.cpu = (key l s).space :=
    (c.getWriteOther .a0 .a2 _ (by decide)).trans h.space
  have b := d.storeStepAt entry (by decide +kernel) (some .a2) .a0 416 p v
    (by rw [ptr];rfl) (metadataAt entry.2.1 2 (by decide)) (c.getWriteSelf _ _) rfl
  have set : Executes l s [plain l.actualEntry 256] e.cpu f.cpu := by
    have x := e.addi entry (by decide +kernel) (some .a0) .a6 424 rfl
    simp only [srcValue,e,Cursor.storeGet,ptr] at x
    exact x
  refine ⟨f,chainAppend a (chainAppend b set),⟨e.getWriteSelf _ _,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) only [f,e,d,Cursor.storeGet,Cursor.getWriteOther,
    Cursor.getWriteSelf,Cursor.liveWrite,Cursor.storeBytes,p,v]

end Quic.CrxCompact.RISCV64
