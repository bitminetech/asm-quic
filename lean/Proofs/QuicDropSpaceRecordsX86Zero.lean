import Proofs.QuicDropSpaceRecordsX86Head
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

theorem zeroWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+186) (sp : s.regs.rsp = fp k+8)
    (bx : s.regs.rbx = connection k)
    (loc : s.regs.rbx + s.mem.readSize .q (s.regs.rsp+40)+488 = offset k.b.state (spaceOutstanding k.q)) :
    walk k (zeroRows k) s (along k (zeroRows k) s) := by
  simp (config := {decide := true}) [zeroRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,bx,out]
  rw [bx,sp,BitVec.add_assoc,BitVec.add_assoc] at loc
  exact loc

theorem zeroOutstanding (h : Config c (progress c.a.data c.a.q c.a.r c.a.r.count) s)
    (pc : s.rip = c.a.b.base+186) (slot : s.mem.readSize .q (out c.key) = w (spaceOffset c.a.q.space)) :
    ∃ t, Route c.a.b.base s (events (zeroRows c.key)) t ∧ Config c (complete c.a.data c.a.q c.a.r) t ∧
      t.rip = c.a.b.base + (if c.a.r.count = 0 then 238 else 216) := by
  let t := along c.key (zeroRows c.key) s
  have outp : s.regs.rsp+40 = out c.key := by rw [h.sp];simp [out,BitVec.add_assoc]
  have loc : s.regs.rbx + s.mem.readSize .q (s.regs.rsp+40)+488 =
      offset c.a.b.state (spaceOutstanding c.a.q) := by
    rw [h.rbx,outp,slot]
    change offset c.a.b.state c.a.q.connection + w (spaceOffset c.a.q.space) + w 488 = _
    rw [Registered.add,Registered.add];rfl
  obtain ⟨run,ok,st⟩ := h.toLive.go (zeroWalk c.key s pc h.sp h.rbx loc) (zeroSafe c)
  have room : spaceOutstanding c.a.q+8 ≤ c.a.b.extent := by
    have := c.valid.layout.spaceRoom
    have := c.valid.room
    omega
  have ctx : Context c (complete c.a.data c.a.q c.a.r) 6 t.mem := by
    change Context _ _ _ (s.mem.writeSize .q (s.regs.rbx+s.mem.readSize .q (s.regs.rsp+40)+488) 0)
    rw [loc];exact h.mem.store room (x := 0) (by decide)
  have head := ctx.geometry ((completeRing c.valid.layout c.a.data).trans c.valid.ring)
  refine ⟨t,run,⟨⟨ctx,ok,st,h.sp⟩,h.rbx,h.rbp,h.r15⟩,?_⟩
  change (if Cc.eval .e (Flags.sub .q (t.mem.readSize .q (s.regs.rbx+2216)) 0 s.flags)
    then c.a.b.base+238 else c.a.b.base+216) = _
  rw [h.rbx,head.count]
  have eq := cmpNE (w c.a.r.count) 0 s.flags
  change (!Cc.eval .e _) = _ at eq
  rw [wn c.valid.small.2.2] at eq
  have z := congrArg Bool.not eq
  rw [Bool.not_not] at z
  rw [z]
  by_cases empty : c.a.r.count = 0 <;> simp [empty]


end Quic.DropSpaceRecords.X86_64
