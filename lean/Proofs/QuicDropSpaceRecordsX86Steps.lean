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

theorem infoAddr (k : Public) (i : Nat) :
    w (position k.r i) + k.b.state + 16 = atInfo k i := by
  rw [BitVec.add_comm (w _)]
  exact Registered.endpoint i k.b.state

theorem probeWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+65) (i : Nat) (sp : s.regs.rsp = fp k+8) (v : s.mem.readSize .q (out k) = w (position k.r i))
    (st : s.regs.r15 = k.b.state) :
    walk k (probeRows k i) s (along k (probeRows k i) s) := by
  simp [out] at v
  simp (config := {decide := true}) [probeRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,out,BitVec.add_assoc,st,v]
  exact (BitVec.add_assoc _ _ _).symm.trans (infoAddr k i)

theorem selectWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+89) :
    walk k (selectRows k) s (along k (selectRows k) s) := by
  simp (config := {decide := true}) [selectRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc]

theorem clearWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+107) (i : Nat) (p : s.regs.rax+16 = atInfo k i) :
    walk k (clearRows k i) s (along k (clearRows k i) s) := by
  simp (config := {decide := true}) [clearRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,p]
  exact p

theorem subWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+133) (bx : s.regs.rbx = connection k) :
    walk k (subRows k) s (along k (subRows k) s) := by
  simp (config := {decide := true}) [subRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,bx]

theorem storeWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+151) (bx : s.regs.rbx = connection k) :
    walk k (storeRows k) s (along k (storeRows k) s) := by
  simp (config := {decide := true}) [storeRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,bx]

theorem resetWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+149) :
    walk k [bare k 42] s (along k [bare k 42] s) := by
  simp (config := {decide := true}) [along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc]

end Quic.DropSpaceRecords.X86_64
