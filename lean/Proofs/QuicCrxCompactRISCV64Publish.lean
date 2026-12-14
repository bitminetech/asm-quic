import Proofs.QuicCrxCompactRISCV64CopyLoop

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def published (l : Load .linuxRV) (s : Guest) : Bytes :=
  encodeWord (encodeWord (liveByte s s.machine) (offset (key l s).space baseOffset)
    (baseWord l s + takenWord l s)) (offset (key l s).space takenOffset) 0

def publishTrace (l : Load .linuxRV) (s : Guest) : List Observation :=
  [plain l.actualEntry 128,
   writeAt l.actualEntry 132 (offset (key l s).space baseOffset) 8,
   writeAt l.actualEntry 136 (offset (key l s).space takenOffset) 8,
   plain l.actualEntry 140,plain l.actualEntry 144]

theorem publish (entry : Entered machine l s) (c : Cursor l s 128) (h : AtEnd c last)
    (enough : (takenWord l s).toNat ≤ last.toNat) :
    ∃ t : Cursor l s 148, Executes l s (publishTrace l s) c.cpu t.cpu ∧
      Copying t (offset (key l s).block (takenWord l s).toNat) (key l s).block
        (last.toNat - (takenWord l s).toNat) ∧ liveByte s t.cpu = published l s := by
  let space := (key l s).space
  let basePtr := offset space baseOffset
  let takenPtr := offset space takenOffset
  let newBase := baseWord l s + takenWord l s
  have wb : MetadataWord (key l s) basePtr := metadataAt entry.2.1 0 (by decide)
  have wt : MetadataWord (key l s) takenPtr := metadataAt entry.2.1 1 (by decide)
  let d := c.write .a3 newBase
  let e := d.store entry basePtr newBase wb
  let f := e.store entry takenPtr 0 wt
  let g := f.write .a5 (last - takenWord l s)
  let j := g.write .a6 ((key l s).block + takenWord l s)
  have a : Executes l s [plain l.actualEntry 128] c.cpu d.cpu := by
    have x := c.bin entry (by decide +kernel) .a3 .a4 .a3 false rfl
    simp only [Bool.false_eq_true,if_false,h.base,h.taken] at x
    exact x
  have sp : G.a0.get d.cpu = space := (c.getWriteOther .a0 .a3 _ (by decide)).trans h.space
  have b := d.storeStepAt entry (by decide +kernel) (some .a3) .a0 400 basePtr newBase
    (by rw [sp];rfl) wb (c.getWriteSelf _ _) rfl
  have clear := e.storeStepAt entry (by decide +kernel) none .a0 408 takenPtr 0
    (by rw [show G.a0.get e.cpu = space from (d.storeGet _ _ _ _ _).trans sp];rfl) wt rfl rfl
  have subtractLen : Executes l s [plain l.actualEntry 140] f.cpu g.cpu := by
    have x := f.bin entry (by decide +kernel) .a5 .a4 .a5 true rfl
    simp (config := {decide := true}) only [if_true,f,e,d,Cursor.storeGet,
      Cursor.getWriteOther,h.high,h.taken] at x
    exact x
  have sourceStart : Executes l s [plain l.actualEntry 144] g.cpu j.cpu := by
    have x := g.bin entry (by decide +kernel) .a1 .a4 .a6 false rfl
    simp (config := {decide := true}) only [if_false,g,f,e,d,Cursor.storeGet,
      Cursor.getWriteOther,h.block,h.taken] at x
    exact x
  have len : last - takenWord l s = BitVec.ofNat 64 (last.toNat - (takenWord l s).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have lt := last.isLt
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show last.toNat - (takenWord l s).toNat < 2^64 by omega)]
    omega
  have addr : offset (key l s).block (takenWord l s).toNat = (key l s).block + takenWord l s := by
    rw [offset,BitVec.ofNat_toNat];rfl
  refine ⟨j,chainAppend a (chainAppend b (chainAppend clear (chainAppend subtractLen sourceStart))),
    ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  all_goals
    simp (config := {decide := true}) only [j,g,f,e,d,Cursor.storeGet,Cursor.getWriteOther,Cursor.getWriteSelf,
      Cursor.liveWrite,Cursor.storeBytes,h.space,h.count,h.taken,h.block,addr,len,h.live,
      published,newBase,basePtr,takenPtr,space]

def bodyLength (l : Load .linuxRV) (s : Guest) :=
  Quic.Reference.CrxCompact.endOf (inputState l s).ranges - (inputState l s).taken

def copiedBlock (l : Load .linuxRV) (s : Guest) :=
  copied (published l s) (key l s).block (inputState l s).taken (bodyLength l s)

def transferTrace (l : Load .linuxRV) (s : Guest) :=
  publishTrace l s ++ copyTrace l.actualEntry (key l s).block (inputState l s).taken 0 (bodyLength l s)

open Quic.Reference.CrxCompact

structure Changes (l : Load .linuxRV) (s : Guest) (last : Word) : Prop where
  small : (countWord l s).toNat ≤ 4
  pos : 0 < (countWord l s).toNat
  hit : checkedEnd l s = some last
  update : willMove l s

theorem Changes.within (ctx : Changes l s last) : last.toNat ≤ 4080 := by
  have code := ctx.update.1
  have matched := checkedLast ctx.small ctx.hit
  unfold status at code
  split at code
  · contradiction
  split at code
  · contradiction
  next fits => rw [matched]; exact Nat.le_of_not_gt fits

theorem Changes.room (ctx : Changes l s last) :
    bodyLength l s + (inputState l s).taken ≤ 4080 := by
  have le : (inputState l s).taken ≤ last.toNat := checkedTaken ctx.pos ctx.hit
  have hi := ctx.within
  rw [bodyLength,← checkedLast ctx.small ctx.hit]
  omega

theorem transfer (entry : Entered machine l s) (ctx : Changes l s last)
    (c : Cursor l s 128) (h : AtEnd c last) :
    ∃ t : Cursor l s 176, Executes l s (transferTrace l s) c.cpu t.cpu ∧
      Stable t ∧ liveByte s t.cpu = copiedBlock l s := by
  obtain ⟨d,header,ready,bytes⟩ := publish entry c h (checkedTaken ctx.pos ctx.hit)
  have enough : 0 + bodyLength l s + (inputState l s).taken ≤ 4080 := by
    rw [Nat.zero_add];exact ctx.room
  have beginCopy : Copying d (offset (key l s).block (0+(inputState l s).taken))
      (offset (key l s).block 0) (bodyLength l s) := by
    rw [Nat.zero_add,offsetZero,bodyLength,← checkedLast ctx.small ctx.hit]
    exact ready
  obtain ⟨t,body,stable,out⟩ := copyLoop entry (published l s) _ _ _ enough d beginCopy
    (by rw [copiedZero];exact bytes)
  rw [Nat.zero_add] at out
  exact ⟨t,chainAppend header body,stable,out⟩

end Quic.CrxCompact.RISCV64
