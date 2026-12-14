import Proofs.QuicCrxCompactRISCV64Retire

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def pairTrace (b p q : Word) : List Observation :=
  [readAt b 264 q 8, readAt b 268 (offset q 8) 8,writeAt b 272 p 8,writeAt b 276 (offset p 8) 8]

theorem slideBody (entry : Entered machine l s) (c : Cursor l s 264) (h : Sliding c i n)
    (small : i+1 < 4) :
    ∃ t : Cursor l s 280, Executes l s (pairTrace l.actualEntry (slot l s i) (slot l s (i+1))) c.cpu t.cpu ∧
      Sliding t i n ∧ liveByte s t.cpu = slidePair (liveByte s c.cpu) (slot l s i) (slot l s (i+1)) := by
  let p := slot l s i
  let q := slot l s (i+1)
  let x := word (liveByte s c.cpu) q
  let y := word (liveByte s c.cpu) (offset q 8)
  let d := c.write .t0 x
  let e := d.write .t1 y
  let f := e.store entry p x (lowMetadata entry i (by omega))
  let g := f.store entry (offset p 8) y (highMetadata entry i (by omega))
  have next : q = offset p 16 := slotSucc _ _
  have a : Executes l s [readAt l.actualEntry 264 q 8] c.cpu d.cpu :=
    c.loadWord entry (by decide +kernel) .a6 .t0 16 q
      (by rw [h.pointer,next];rfl) (lowMetadata entry _ small) rfl
  have ptr : G.a6.get d.cpu = p := (c.getWriteOther .a6 .t0 _ (by decide)).trans h.pointer
  have b : Executes l s [readAt l.actualEntry 268 (offset q 8) 8] d.cpu e.cpu :=
    d.loadWord entry (by decide +kernel) .a6 .t1 24 (offset q 8)
      (by rw [ptr,next,offsetAdd];rfl) (highMetadata entry _ small) rfl
  have base : G.a6.get e.cpu = p := (d.getWriteOther .a6 .t1 _ (by decide)).trans ptr
  have w1 : Executes l s [writeAt l.actualEntry 272 p 8] e.cpu f.cpu :=
    e.storeStepAt entry (by decide +kernel) (some .t0) .a6 0 p x
      (by rw [base];exact BitVec.add_zero _) (lowMetadata entry i (by omega))
      ((d.getWriteOther .t0 .t1 _ (by decide)).trans (c.getWriteSelf _ _)) rfl
  have w2 : Executes l s [writeAt l.actualEntry 276 (offset p 8) 8] f.cpu g.cpu :=
    f.storeStepAt entry (by decide +kernel) (some .t1) .a6 8 (offset p 8) y
      (by rw [show G.a6.get f.cpu = p from (e.storeGet _ _ _ _ _).trans base];rfl)
      (highMetadata entry i (by omega)) ((e.storeGet _ _ _ _ _).trans (d.getWriteSelf _ _)) rfl
  refine ⟨g,chainAppend a (chainAppend b (chainAppend w1 w2)),⟨?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) only [g,f,e,d,Cursor.storeGet,Cursor.storeBytes,
    Cursor.getWriteOther,Cursor.liveWrite,h.pointer,h.counter,slidePair,p,q,x,y]

theorem slideAdvance (entry : Entered machine l s) (c : Cursor l s 280) (h : Sliding c i (n+1)) :
    ∃ t : Cursor l s 260, Executes l s [plain l.actualEntry 280,plain l.actualEntry 284,
      plain l.actualEntry 288] c.cpu t.cpu ∧ Sliding t (i+1) n ∧ liveByte s t.cpu = liveByte s c.cpu := by
  let d := c.write .a6 (slot l s (i+1))
  let e := d.write .a2 (BitVec.ofNat 64 n)
  have a : Executes l s [plain l.actualEntry 280] c.cpu d.cpu := by
    have x := c.addi entry (by decide +kernel) (some .a6) .a6 16 rfl
    change Executes l s [plain l.actualEntry 280] c.cpu (c.write .a6 (offset (G.a6.get c.cpu) 16)).cpu at x
    rw [h.pointer,slot,←slotSucc] at x
    exact x
  have b : Executes l s [plain l.actualEntry 284] d.cpu e.cpu := by
    have x := d.addi entry (by decide +kernel) (some .a2) .a2 (-1) rfl
    change Executes l s [plain l.actualEntry 284] d.cpu
      (d.write .a2 (G.a2.get d.cpu + (-1#64))).cpu at x
    have sub : G.a2.get d.cpu + (-1#64) = BitVec.ofNat 64 n := by
      rw [c.getWriteOther .a2 .a6 _ (by decide),h.counter,BitVec.ofNat_add]
      bv_omega
    rw [sub] at x
    exact x
  have back := e.direct entry (by decide +kernel) 260 (by decide) (-28)
    (by change l.actualEntry + 288#64 + (-28#64) = l.actualEntry + 260#64;bv_omega) rfl
  refine ⟨e.jump 260,chainAppend a (chainAppend b back),⟨?_,?_⟩,rfl⟩
  all_goals simp (config := {decide := true}) only [Cursor.jumpReg,e,d,Cursor.getWriteSelf,Cursor.getWriteOther]

end Quic.CrxCompact.RISCV64
