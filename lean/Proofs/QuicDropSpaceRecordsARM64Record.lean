import Proofs.QuicDropSpaceRecordsARM64Test

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

open Quic.RecordAt.ARM64 (EqualEntry inputWords referenceValue)

theorem slotAligned (c : Call os) :
    (fp c.a.b+96).toNat % 8 = 0 ∧ (fp c.a.b+104).toNat % 8 = 0 := by
  have h := c.alignedFP
  simp only [BitVec.toNat_add]
  change ((fp c.a.b).toNat+96)%2^64%8 = 0 ∧ ((fp c.a.b).toNat+104)%2^64%8 = 0
  omega

theorem recEntry (ok : Config c d s) (hr : ring d c.a.q = c.a.r) (hi : i < c.a.r.count)
    (pc : s.pc = c.a.b.base-720) (x0 : reg s 0 = conn c.a.b c.a.q)
    (x1 : reg s 1 = fp c.a.b+96) (x2 : reg s 2 = fp c.a.b+104)
    (slot : s.mem.read64 (fp c.a.b+96) = w i) :
    EqualEntry (c.a.b.base-720) s ∧ Quic.RecordAt.Registered.Position (inputWords s) ∧
    referenceValue s = w (position c.a.r i) := by
  have p := ok.mem.permits
  have header := ok.mem.geometry hr
  have input : inputWords s = args c.a.r i := by
    change Quic.RecordAt.Registered.Input.mk (s.mem.read64 (reg s 0+2192))
      (s.mem.read64 (reg s 0+2200)) (s.mem.read64 (reg s 0+2208)) (s.mem.read64 (reg s 1)) = _
    rw [x0,x1,slot,header.records,header.capacity,header.head];rfl
  obtain ⟨layout,scan,out⟩ := c.valid.lookup hi
  rw [← input] at scan out
  have fitConn : Fits c.a.b.ram (conn c.a.b c.a.q) 2216 :=
    fits c.valid.ext (i := c.a.q.connection) (by have := c.valid.room;change _ ≤ c.a.b.extent;omega) (by decide)
  have fitI : Fits (stack c.a.b) (fp c.a.b+96) 8 := c.ws (j := 12) (by decide)
  have fitO : Fits (stack c.a.b) (fp c.a.b+104) 8 := c.ws (j := 13) (by decide)
  have code := c.protectedText (lookupText c.a.b) (by simp)
  have sep := separate c.valid.ext c.fs c.noAlias fitConn fitO
  have io := stackApart c.a.b (i := 12) (j := 13) (by decide) (by decide)
  have text := c.textApart (.inr fitO) (lookupText c.a.b) (by simp [Text])
  obtain ⟨ai,ao⟩ := slotAligned c
  unfold reg at x0 x1 x2
  refine ⟨⟨p.record,ok.running,pc,?_,?_,?_,?_,?_,?_,?_,code.1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,scan,out⟩
  · rw [x0];exact c.valid.connAligned
  · rw [x1];exact ai
  · rw [x2];exact ao
  · rw [ok.sp];exact c.alignedFP
  · rw [x0];exact fitConn.valid c.valid.ext
  · rw [x1];exact fitI.valid c.fs
  · rw [x2];exact fitO.valid c.fs
  · rw [x0];exact p.stateRead _ (c.fitsConn (j := 2208) (by decide))
  · rw [x1];exact p.stackRead _ fitI
  · rw [x0];exact p.stateRead _ (c.fitsConn (j := 2192) (by decide))
  · rw [x0];exact p.stateRead _ (c.fitsConn (j := 2200) (by decide))
  · rw [x2];exact p.stackWrite _ fitO
  · rw [x2,x0];exact fun k hk j hj => (sep j hj k hk).symm
  · rw [x2,x1];exact fun k hk j hj => (io j hj k hk).symm
  · rw [x2];exact fun k hk j hj => (text j hj k hk).symm
  · change Quic.RecordAt.RingLayout (inputWords s).ringBase (inputWords s).head
      (inputWords s).capacity (inputWords s).index
    rw [input];exact layout

def recordTrace (b : Buffers) (q : Request) :=
  (Quic.RecordAt.ARM64.expectedTrace (b.base-720) (conn b q) (fp b+96) (fp b+104)).map Event.nested

theorem lookupReturn (ok : Config c d s) (hr : ring d c.a.q = c.a.r) (hi : i < c.a.r.count)
    (pc : s.pc = c.a.b.base-720) (x0 : reg s 0 = conn c.a.b c.a.q)
    (x1 : reg s 1 = fp c.a.b+96) (x2 : reg s 2 = fp c.a.b+104)
    (slot : s.mem.read64 (fp c.a.b+96) = w i) (lr : reg s 30 = addr c.a.b.base 21)
    (idx : reg s 21 = w i) :
    ∃ t, Route c.a.b s (recordTrace c.a.b c.a.q) t ∧ Config c d t ∧
      t.pc = addr c.a.b.base 21 ∧ reg t 21 = w i ∧
      t.mem.read64 (fp c.a.b+104) = w (position c.a.r i) := by
  obtain ⟨e,pos,out⟩ := recEntry ok hr hi pc x0 x1 x2 slot
  let base := c.a.b.base-720
  let t := Quic.RecordAt.ARM64.executeDecoded base s
  have f := Route.record (b := c.a.b) e pos lr (Quic.RecordAt.ARM64.fetchedSteps base s e)
  have trace := (Quic.RecordAt.ARM64.traceCoverage base s e).1
  unfold reg at x0 x1 x2
  rw [x0,x1,x2] at trace
  rw [trace] at f
  obtain ⟨_,ret,sp,live,regs,env⟩ := Quic.RecordAt.ARM64.callGuarantee base s e
  have mem : t.mem = s.mem.write64 (fp c.a.b+104) (w (position c.a.r i)) := by
    have exactMem := (Quic.RecordAt.ARM64.exactEffect base s e).1
    rw [x2,out] at exactMem;exact exactMem
  have ambientT : ambient t = ambient s := congrArg (fun a : State => {a with sp := 0}) env
  have r (j : BitVec 5) (a : j ≠ 0) (b : j ≠ 3) (d : j ≠ 4) : reg t j = reg s j := by
    simp only [reg,State.readReg64]
    rw [show t.regs.read j = s.regs.read j from regs j a b d]
  refine ⟨t,f,⟨⟨?_,sp.trans ok.sp,live,ambientT.trans ok.fixed,
    ⟨(r 18 (by decide) (by decide) (by decide)).trans ok.x18.1,
     (regs 31 (by decide) (by decide) (by decide)).trans ok.x18.2⟩⟩,
    (r 19 (by decide) (by decide) (by decide)).trans ok.x19,
    (r 20 (by decide) (by decide) (by decide)).trans ok.x20,
    (r 27 (by decide) (by decide) (by decide)).trans ok.x27⟩,ret.trans lr,
    (r 21 (by decide) (by decide) (by decide)).trans idx,?_⟩
  · rw [mem];exact ok.mem.push 13 (by decide) (by decide) _
  · rw [mem];exact Quic.RecordAt.ARM64.read64_write64 _ _ _

end Quic.DropSpaceRecords.ARM64
