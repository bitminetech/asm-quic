import Proofs.QuicDropSpaceRecordsX86Memory
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

def along (k : Public) (xs : List Row) (s : Cpu) := xs.foldl (fun t row => scalar k.b.base t row.1) s

theorem beginSafe (c : Call os) :
    Safe c.a.b.base (beginRows c.key) := by
  simp [Safe,beginRows,bare,write,read]
  exact ⟨c.apartStack (j := 104) (by decide),
    c.apartStack (j := 96) (by decide),
    c.apartStack (j := 88) (by decide),
    c.apartStack (j := 80) (by decide),
    c.apartStack (j := 72) (by decide),
    c.apartStack (j := 64) (by decide)⟩

theorem guardSafe (c : Call os) :
    Safe c.a.b.base (guardRows c.key) := by
  simp [Safe,guardRows,bare,write,read]

theorem lookupSafe (c : Call os) :
    Safe c.a.b.base (lookupRows c.key) := by
  simp [Safe,lookupRows,bare,write,read]
  exact ⟨c.apartStack (j := 40) (by decide),
    by simpa [addr,link] using c.apartStack (j := 0) (by decide)⟩

theorem probeSafe (c : Call os) (i : Nat) :
    Safe c.a.b.base (probeRows c.key i) := by
  simp [Safe,probeRows,bare,write,read]

theorem selectSafe (c : Call os) :
    Safe c.a.b.base (selectRows c.key) := by
  simp [Safe,selectRows,bare,write,read]

theorem clearSafe (c : Call os) (hi : i < c.a.r.count) :
    Safe c.a.b.base (clearRows c.key i) := by
  simp [Safe,clearRows,bare,write,read]
  exact (c.apartRAM (c.fitsRAM (c.valid.info hi)))

theorem subSafe (c : Call os) :
    Safe c.a.b.base (subRows c.key) := by
  simp [Safe,subRows,bare,write,read]

theorem storeSafe (c : Call os) :
    Safe c.a.b.base (storeRows c.key) := by
  simp [Safe,storeRows,bare,write,read]
  exact (c.apartRAM (c.fitsConn (j := 2224) (by decide)))

theorem spaceSafe (c : Call os) :
    Safe c.a.b.base (spaceRows c.key) := by
  simp [Safe,spaceRows,bare,write,read]
  exact ⟨c.apartStack (j := 40) (by decide),
    by simpa [addr,link] using c.apartStack (j := 0) (by decide)⟩

theorem zeroSafe (c : Call os) :
    Safe c.a.b.base (zeroRows c.key) := by
  have room : spaceOutstanding c.a.q+8 ≤ c.a.b.extent := by
    have := c.valid.layout.spaceRoom
    have := c.valid.room
    omega
  simp [Safe,zeroRows,bare,write,read]
  exact (c.apartRAM (c.fitsRAM (j := spaceOutstanding c.a.q) room))

theorem tidySafe (c : Call os) :
    Safe c.a.b.base (tidyRows c.key) := by
  simp [Safe,tidyRows,bare,write,read]
  exact by simpa [addr,link] using c.apartStack (j := 0) (by decide)

theorem endSafe (c : Call os) :
    Safe c.a.b.base (endRows c.key) := by
  simp [Safe,endRows,bare,write,read]

structure Live (c : Call os) (d : Bytes) (s : Cpu) : Prop where
  mem : Context c d 6 s.mem
  live : s.ms = none
  stable : ambient s = ambient c.s
  sp : s.regs.rsp = fp c.key+8

structure Config (c : Call os) (d : Bytes) (s : Cpu) : Prop extends Live c d s where
  rbx : s.regs.rbx = connection c.key
  rbp : s.regs.rbp = w c.a.q.space
  r15 : s.regs.r15 = c.a.b.state

structure Loop (c : Call os) (i : Nat) (d : Bytes) (s : Cpu) : Prop extends Config c d s where
  idx : s.regs.r12 = w i

structure Ready (c : Call os) (i : Nat) (d : Bytes) (s : Cpu) : Prop extends Loop c i d s where
  pc : s.rip = c.a.b.base+30

theorem Live.go (h : Live c d s) {rows : List Row} (r : walk c.key rows s t)
    (safe : Safe c.a.b.base rows) :
    Route c.a.b.base s (events rows) t ∧ t.ms = none ∧ ambient t = ambient c.s := by
  obtain ⟨f,_,ok,stable⟩ := segment r safe h.mem.code.image h.live c.canonicalCode
  exact ⟨f,ok,stable.trans h.stable⟩

theorem Loop.go (h : Loop c i d s) {rows : List Row} (r : walk c.key rows s t)
    (safe : Safe c.a.b.base rows) (mem : t.mem = s.mem) (sp : t.regs.rsp = s.regs.rsp)
    (bx : t.regs.rbx = s.regs.rbx) (bp : t.regs.rbp = s.regs.rbp)
    (r15 : t.regs.r15 = s.regs.r15) (idx : t.regs.r12 = s.regs.r12) :
    Route c.a.b.base s (events rows) t ∧ Loop c i d t := by
  obtain ⟨f,ok,st⟩ := h.toLive.go r safe
  exact ⟨f,⟨⟨⟨mem.symm ▸ h.mem,ok,st,sp.trans h.sp⟩,bx.trans h.rbx,bp.trans h.rbp,r15.trans h.r15⟩,
    idx.trans h.idx⟩⟩

end Quic.DropSpaceRecords.X86_64
