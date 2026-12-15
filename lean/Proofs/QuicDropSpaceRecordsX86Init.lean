import Proofs.QuicDropSpaceRecordsX86Safe
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

theorem beginWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base) (sp : s.regs.rsp = k.b.sp)
    (src : s.regs.rsi = k.b.request) : walk k (beginRows k) s (along k (beginRows k) s) := by
  simp (config := {decide := true}) [beginRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,src,fp]
  all_goals repeat' first | apply And.intro | bv_omega

def savedMem (c : Call os) : Nat → Mem
  | 0 => c.s.mem
  | n+1 => (savedMem c n).writeSize .q (slot c.key n) (savedValue c.s n)

theorem savedOK (c : Call os) (n : Nat) (hn : n ≤ 6) :
    Context c c.a.data n (savedMem c n) := by
  induction n with
  | zero => exact Context.init c
  | succ n ih => exact (ih (by omega)).save hn

def initialMem (s : Cpu) : Mem :=
  ((((((s.mem.writeSize .q (s.regs.rsp-8) s.regs.rbx).writeSize .q (s.regs.rsp-8-8) s.regs.rbp).writeSize .q (s.regs.rsp-8-8-8) s.regs.r12).writeSize .q (s.regs.rsp-8-8-8-8) s.regs.r13).writeSize .q (s.regs.rsp-8-8-8-8-8) s.regs.r14).writeSize .q (s.regs.rsp-8-8-8-8-8-8) s.regs.r15)

theorem initialFacts (k : Public) (s : Cpu) :
    let t := along k (beginRows k) s
    t.mem = initialMem s ∧ t.regs.rsp = s.regs.rsp-8-8-8-8-8-8-56 ∧
    t.regs.rbx = t.mem.readSize .q s.regs.rsi + s.regs.rdi ∧
    t.regs.rbp = t.mem.readSize .q (s.regs.rsi+8) ∧ t.regs.r15 = s.regs.rdi ∧
    t.regs.r12 = w 0 ∧ t.rip = k.b.base+30 := by
  simp (config := {decide := true}) [along,beginRows,bare,read,write,scalar,Regs.set,
    Regs.get,logic,Cpu.undefBit,Oracle.draw,addr,offsets,initialMem,w]

theorem beginLoop (c : Call os) :
    ∃ s, Route c.a.b.base c.s (events (beginRows c.key)) s ∧ Ready c 0 c.a.data s := by
  let k := c.key
  let s := along k (beginRows k) c.s
  have path := beginWalk k c.s c.entry c.sp c.source
  obtain ⟨f,_,live,stable⟩ := segment path (beginSafe c) c.code.image c.running c.canonicalCode
  have sp : c.s.regs.rsp = k.b.sp := c.sp
  have p5 : k.b.sp-8-8-8-8-8-8 = fp k+64 := by unfold fp;bv_omega
  have low : fp k+64-56 = fp k+8 := by bv_omega
  obtain ⟨memory,stackPtr,bx,bp,r15,index,pc⟩ := initialFacts k c.s
  have mem : s.mem = savedMem c 6 := by
    have a0 : c.s.regs.rsp-8 = slot c.key 0 := by
      rw [c.sp];change c.a.b.sp-8 = c.a.b.sp-112+104;bv_omega
    have a1 : c.s.regs.rsp-8-8 = slot c.key 1 := by
      rw [c.sp];change c.a.b.sp-8-8 = c.a.b.sp-112+96;bv_omega
    have a2 : c.s.regs.rsp-8-8-8 = slot c.key 2 := by
      rw [c.sp];change c.a.b.sp-8-8-8 = c.a.b.sp-112+88;bv_omega
    have a3 : c.s.regs.rsp-8-8-8-8 = slot c.key 3 := by
      rw [c.sp];change c.a.b.sp-8-8-8-8 = c.a.b.sp-112+80;bv_omega
    have a4 : c.s.regs.rsp-8-8-8-8-8 = slot c.key 4 := by
      rw [c.sp];change c.a.b.sp-8-8-8-8-8 = c.a.b.sp-112+72;bv_omega
    have a5 : c.s.regs.rsp-8-8-8-8-8-8 = slot c.key 5 := by
      rw [c.sp];change c.a.b.sp-8-8-8-8-8-8 = c.a.b.sp-112+64;bv_omega
    refine memory.trans ?_
    unfold initialMem
    rw [a5,a4,a3,a2,a1,a0]
    rfl
  have ctx : Context c c.a.data 6 s.mem := by rw [mem];exact savedOK c 6 (by decide)
  have req := c.valid.request
  unfold decode at req
  have ηq : c.a.q = Request.mk c.a.q.connection c.a.q.space := rfl
  have parts := Request.mk.inj (req.trans ηq)
  have rd0 : s.mem.readSize .q c.s.regs.rsi = w c.a.q.connection := by
    rw [c.source,RingTidy.X86_64.readWord]
    have val := ctx.input.read c.fi (i := 0) (by simp [Buffers.input])
    rw [parts.1] at val
    simpa [offset,Buffers.input] using val
  have rd8 : s.mem.readSize .q (c.s.regs.rsi+8) = w c.a.q.space := by
    rw [c.source,RingTidy.X86_64.readWord]
    exact (ctx.input.read c.fi (i := 8) (by simp [Buffers.input])).trans (congrArg w parts.2)
  refine ⟨s,f,⟨⟨⟨⟨ctx,live,stable,?_⟩,?_,bp.trans rd8,r15.trans c.state⟩,index⟩,pc⟩⟩
  · refine stackPtr.trans ?_
    rw [sp,p5,low]
  · refine bx.trans ?_
    change s.mem.readSize .q c.s.regs.rsi + c.s.regs.rdi = _
    rw [rd0,c.state,BitVec.add_comm]
    rfl

end Quic.DropSpaceRecords.X86_64
