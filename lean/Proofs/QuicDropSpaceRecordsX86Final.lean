import Proofs.QuicDropSpaceRecordsX86Output
import Proofs.QuicRingTidyX86
import Proofs.QuicDropSpaceRecordsX86Tidy
import Proofs.QuicDropSpaceRecordsX86Ambient
import Proofs.QuicDropSpaceRecordsX86Bounds
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 950000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

open Quic.RingTidy.X86_64 (referenceMemory referenceHead referenceCount slotLive)
open Registered (tidyFrom)

theorem Last.returned (h : Last c s) :
    ∃ t, Route c.a.b.base s (tidyTrace c.key) t ∧
      Live c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) t ∧ t.rip = c.a.b.base+238 := by
  obtain ⟨es,t,f,ret,_,running,mem,sp,regs,_,_,_,pub⟩ :=
    Quic.RingTidy.X86_64.trace_execution _ s h.entry
  rw [pub,h.trace] at f
  have bound : ∀ e ∈ tidyTrace c.a.key, (e.1-(c.a.b.base-80)).toNat < 66 := localTidy c.a.key
  have stable := tidyAmbient f
  have post : Context c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) 6 t.mem := by
    rw [mem];exact h.output
  rw [h.lr] at ret
  rw [Call.key]
  exact ⟨t,Route.tidy h.entry h.lr f bound ret,
    ⟨post,running,stable.trans h.ctx.fixed,by rw [sp,h.ctx.sp];rfl⟩,ret⟩

theorem tidyWalk (k : Public) (s : Cpu) (pc : s.rip = k.b.base+216) (sp : s.regs.rsp = fp k+8)
    (bx : s.regs.rbx = connection k) : walk k (tidyRows k) s (along k (tidyRows k) s) := by
  simp (config := {decide := true}) [tidyRows,along,walk,bare,read,write,ReturnCanonical,observe,selected,encodings,site,offsets,lengths,scalar,addr,Regs.get,Regs.set,Ea.addr,Ea.offset,Scale.toVal,logic,shr,Cpu.undefBit,Oracle.draw,BitVec.add_assoc,pc,sp,bx,link]
  all_goals bv_omega

theorem tidyFacts (k : Public) (s : Cpu) :
    let t := along k (tidyRows k) s
    t.regs.rsp = s.regs.rsp-8 ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
    t.regs.r15 = s.regs.r15 ∧ t.rip = k.b.base-80 ∧ t.regs.rdi = s.regs.rbx+2200 ∧
    t.regs.rsi = s.mem.readSize .q (s.regs.rbx+2192) + s.regs.r15 := by
  simp (config := {decide := true}) [along,tidyRows,write,read,bare,scalar,Regs.set,addr,offsets]

theorem invokeTidy (h : Config c (complete c.a.data c.a.q c.a.r) s) (pos : 0 < c.a.r.count)
    (pc : s.rip = c.a.b.base+216) :
    ∃ t, Route c.a.b.base s (events (tidyRows c.key) ++ tidyTrace c.key) t ∧
      Live c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) t ∧ t.rip = c.a.b.base+238 := by
  let u := along c.key (tidyRows c.key) s
  have header := h.mem.geometry ((completeRing c.valid.layout c.a.data).trans c.valid.ring)
  obtain ⟨run,ok,st⟩ := h.toLive.go (tidyWalk c.key s pc h.sp h.rbx) (tidySafe c)
  have sp : s.regs.rsp-8 = link c.key := by rw [h.sp];unfold link;bv_omega
  have mem : u.mem = s.mem.writeSize .q (link c.key) (c.a.b.base+238) := by
    simp (config := {decide := true}) [u,along,tidyRows,write,read,bare,scalar,Regs.set,addr,offsets,
      show c.key.b.base = c.a.b.base from rfl,← sp]
  obtain ⟨sp',bx,bp,r15,ip,x,y⟩ := tidyFacts c.key s
  have nx : Nested c (complete c.a.data c.a.q c.a.r) u :=
    ⟨by rw [mem];exact h.mem.putLink _,ok,st,sp'.trans sp,bx.trans h.rbx,bp.trans h.rbp,r15.trans h.r15⟩
  have entry : Last c u := by
    refine ⟨nx,pos,ip,?_,?_,?_⟩
    · exact x.trans (congrArg (· + 2200) h.rbx)
    · refine y.trans ?_
      rw [h.rbx,header.records,h.r15,BitVec.add_comm];rfl
    · rw [nx.sp,mem];exact Quic.TPInt.X86_64.read_write_word _ _ _
  obtain ⟨t,p,next⟩ := entry.returned
  exact ⟨t,run.append p,next⟩


end Quic.DropSpaceRecords.X86_64
