import Proofs.QuicDropSpaceRecordsX86Record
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

theorem lookupWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+39) (sp : s.regs.rsp = fp k+8) :
    walk k (lookupRows k) s (along k (lookupRows k) s) := by
  simp (config := {decide := true}) [lookupRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,arg,link,out]
  all_goals repeat' first | apply And.intro | bv_omega

theorem invokeLookup (h : Loop c i d s) (hr : ring d c.a.q = c.a.r) (hi : i < c.a.r.count)
    (pc : s.rip = c.a.b.base+39) :
    ∃ t, Route c.a.b.base s (events (lookupRows c.key) ++ recordTrace c.key) t ∧ Loop c i d t ∧
      t.rip = c.a.b.base+65 ∧ t.mem.readSize .q (out c.key) = w (position c.a.r i) := by
  let u := along c.key (lookupRows c.key) s
  have path := lookupWalk c.key s pc h.sp
  obtain ⟨run,ok,st⟩ := h.toLive.go path (lookupSafe c)
  have sp : s.regs.rsp-8 = link c.key := by rw [h.sp];unfold link;bv_omega
  have a : s.regs.rsp+32 = arg c.key := by rw [h.sp];simp [arg,BitVec.add_assoc]
  have o : s.regs.rsp+40 = out c.key := by rw [h.sp];simp [out,BitVec.add_assoc]
  have mem : u.mem = prepare c.key s.mem (w i) (c.a.b.base+65) := by
    simp (config := {decide := true}) [u,along,lookupRows,write,bare,scalar,Regs.set,addr,offsets,
      h.idx,prepare,show c.key.b.base = c.a.b.base from rfl]
    change (s.mem.writeSize .q (s.regs.rsp+32) (w i)).writeSize .q (s.regs.rsp-8) (c.a.b.base+65) = _
    rw [a,sp];rfl
  have nx : Nested c d u := ⟨by rw [mem];exact h.mem.startCall _ _,ok,st,sp,h.rbx,h.rbp,h.r15⟩
  obtain ⟨v,l⟩ := prepared c.key s.mem (w i) (c.a.b.base+65)
  obtain ⟨t,p,z⟩ := recReturn nx hr hi rfl h.rbx a o (by rw [mem];exact v)
    (by rw [nx.sp,mem];exact l) h.idx
  exact ⟨t,run.append p,z⟩

end Quic.DropSpaceRecords.X86_64
