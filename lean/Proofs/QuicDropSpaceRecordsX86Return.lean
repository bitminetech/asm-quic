import Proofs.QuicDropSpaceRecordsX86Pre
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

structure Done (c : Call os) (d : Bytes) (s : Cpu) : Prop where
  memory : Context c d 6 s.mem
  pc : s.rip = c.a.b.ret
  status : s.regs.rax = 0
  abi : ABI c.s s

theorem endWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+238) (sp : s.regs.rsp = fp k+8)
    (ok : canonical (s.mem.readSize .q k.b.sp) = true) :
    walk k (endRows k) s (along k (endRows k) s) := by
  have endp : fp k+112#64 = k.b.sp := by unfold fp;bv_omega
  simp (config := {decide := true}) [endRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,endp,ok]

theorem finishReturn (h : Live c d s) (pc : s.rip = c.a.b.base+238) :
    ∃ t, Route c.a.b.base s (events (endRows c.key)) t ∧ Done c d t := by
  let t := along c.key (endRows c.key) s
  have ok : canonical (s.mem.readSize .q c.a.b.sp) = true := by rw [h.mem.link];exact c.resume
  obtain ⟨run,live,stable⟩ := h.go (endWalk c.key s pc h.sp ok) (endSafe c)
  have sp : s.regs.rsp = c.a.b.sp-112+8 := h.sp
  have top : s.regs.rsp+56+8+8+8+8+8+8 = c.a.b.sp := by rw [sp];bv_omega
  refine ⟨t,run,⟨h.mem,?_,rfl,live,?_,stable,?_⟩⟩
  · change s.mem.readSize .q (s.regs.rsp+56+8+8+8+8+8+8) = _
    rw [top,h.mem.link]
  · change s.regs.rsp+56+8+8+8+8+8+8+8 = _
    rw [top,c.sp]
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · change s.mem.readSize .q (s.regs.rsp+56+8+8+8+8+8) = savedValue c.s 0
      have p : s.regs.rsp+56+8+8+8+8+8 = slot c.key 0 := by
        rw [sp];change _ = c.a.b.sp-112+104;bv_omega
      rw [p];exact h.mem.saved 0 (by decide)
    · change s.mem.readSize .q (s.regs.rsp+56+8+8+8+8) = savedValue c.s 1
      have p : s.regs.rsp+56+8+8+8+8 = slot c.key 1 := by
        rw [sp];change _ = c.a.b.sp-112+96;bv_omega
      rw [p];exact h.mem.saved 1 (by decide)
    · change s.mem.readSize .q (s.regs.rsp+56+8+8+8) = savedValue c.s 2
      have p : s.regs.rsp+56+8+8+8 = slot c.key 2 := by
        rw [sp];change _ = c.a.b.sp-112+88;bv_omega
      rw [p];exact h.mem.saved 2 (by decide)
    · change s.mem.readSize .q (s.regs.rsp+56+8+8) = savedValue c.s 3
      have p : s.regs.rsp+56+8+8 = slot c.key 3 := by
        rw [sp];change _ = c.a.b.sp-112+80;bv_omega
      rw [p];exact h.mem.saved 3 (by decide)
    · change s.mem.readSize .q (s.regs.rsp+56+8) = savedValue c.s 4
      have p : s.regs.rsp+56+8 = slot c.key 4 := by
        rw [sp];change _ = c.a.b.sp-112+72;bv_omega
      rw [p];exact h.mem.saved 4 (by decide)
    · change s.mem.readSize .q (s.regs.rsp+56) = savedValue c.s 5
      have p : s.regs.rsp+56 = slot c.key 5 := by
        rw [sp];change _ = c.a.b.sp-112+64;bv_omega
      rw [p];exact h.mem.saved 5 (by decide)


end Quic.DropSpaceRecords.X86_64
