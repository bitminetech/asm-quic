import Proofs.QuicDropSpaceRecordsARM64Step

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 780000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

structure Header (c : Call os) (m : Memory) : Prop where
  records : m.read64 (conn c.a.b c.a.q+2192) = w c.a.r.records
  capacity : m.read64 (conn c.a.b c.a.q+2200) = w c.a.r.capacity
  head : m.read64 (conn c.a.b c.a.q+2208) = w c.a.r.head
  count : m.read64 (conn c.a.b c.a.q+2216) = w c.a.r.count

theorem Context.geometry (h : Context c d 12 m) (hr : ring d c.a.q = c.a.r) : Header c m := by
  have parts : readWord d (c.a.q.connection+2192) = c.a.r.records ∧
      readWord d (c.a.q.connection+2200) = c.a.r.capacity ∧
      readWord d (c.a.q.connection+2208) = c.a.r.head ∧
      readWord d (c.a.q.connection+2216) = c.a.r.count := by
    have ηr : c.a.r = Ring.mk c.a.r.records c.a.r.capacity c.a.r.head c.a.r.count := rfl
    unfold ring at hr
    exact Ring.mk.inj (hr.trans ηr)
  exact ⟨(h.header (i := 2192) (by decide)).trans (congrArg w parts.1),
    (h.header (i := 2200) (by decide)).trans (congrArg w parts.2.1),
    (h.header (i := 2208) (by decide)).trans (congrArg w parts.2.2.1),
    (h.header (i := 2216) (by decide)).trans (congrArg w parts.2.2.2)⟩

theorem tested (h : Ready c i d s) (hr : ring d c.a.q = c.a.r) (hi : i ≤ c.a.r.count) :
    ∃ t, Route c.a.b s (test c.a.b c.a.q) t ∧ Config c d t ∧ reg t 21 = w i ∧
      t.pc = addr c.a.b.base (if c.a.r.count ≤ i then 41 else 15) := by
  have p := h.mem.permits
  have ok : s.mem.canRead (reg s 19+2216) 8 = true := by
    rw [h.x19];exact p.stateRead _ (c.fitsConn (j := 2216) (by decide))
  obtain ⟨t,f,pc,mem,sp,live,amb,raw,regs⟩ := guard c.a.b.base s p.image h.running h.pc ok
  have small := c.valid.small.2.2
  rw [h.x19] at f
  rw [h.x19,(h.mem.geometry hr).count,h.index,wn small,wn (n := i) (by omega)] at pc
  have aux : ambient t = ambient s := congrArg (fun u : State => {u with sp := 0}) amb
  refine ⟨t,.scalar f ?_,⟨⟨mem.symm ▸ h.mem,sp.trans h.sp,live,aux.trans h.fixed,
    ⟨(regs 18 (by decide)).trans h.x18.1,
     raw.trans h.x18.2⟩⟩,(regs 19 (by decide)).trans h.x19,
    (regs 20 (by decide)).trans h.x20,(regs 27 (by decide)).trans h.x27⟩,
    (regs 21 (by decide)).trans h.index,pc⟩
  simp (disch := decide) [test,here,readHere]

end Quic.DropSpaceRecords.ARM64
