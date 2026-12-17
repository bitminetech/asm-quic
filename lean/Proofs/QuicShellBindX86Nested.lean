import Proofs.QuicWinsockX86Startup
import Proofs.QuicWinsockX86Reset
import Proofs.QuicShellFcntlX86Equal
import Proofs.QuicShellBindX86Linux

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report Outcome)
variable {r : Report} {d : Option Word} {o : Outcome} {target back : Word}

structure Nested (os : OS) (p : Key) (s t : Cpu) (r : Report) (d : Option Word)
    (target back : Word) : Prop extends Kept os p s t r d where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.ms = none
  sp : t.regs.rsp = nestedSP (profile os) p
  pc : t.rip = target
  ret : t.mem.readSize .q (nestedSP (profile os) p) = back
  df : t.flags.df = false
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

theorem staticOf (f : Frame os p m z) : Static (profile os) p m z := by
  intro x no
  exact f x (fun hit => no (hit.imp_left Or.inl))

theorem Nested.restore (g : Geometry .bind (profile os) p)
    (h : Nested os p s u r d target back)
    (abi : ABI u t) (frame : MemoryFrame (transient os p) u.mem t.mem)
    (cont : back = plus p.entry off) : Positioned os p s t off r d := by
  have stack : Before os p u.mem t.mem := MemoryFrame.weaken frame (fun _ hit => hit.1)
  have wide : Frame os p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken frame (fun _ hit => .inl hit.1))
  obtain ⟨live,pc,sp,bx,bp,r12,r13,_,_,df,fs,gs,csr⟩ := abi
  have top : u.regs.rsp+8 = p.frame .bind (profile os) := by
    rw [h.sp];cases os <;> exact BitVec.sub_add_cancel _ _
  have stable : Stable os p s t := ⟨wide,h.stored.extend g frame,live,sp.trans top,
    df,fs.trans h.fs,gs.trans h.gs,csr.trans h.csr⟩
  rw [h.sp,h.ret] at pc
  exact ⟨stable,⟨bx.trans h.ctx,bp.trans h.input,r12.trans h.output,
    fun x hx => r13.trans (h.handle x hx),Draft.stack g h.draft stack⟩,pc.trans cont⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
