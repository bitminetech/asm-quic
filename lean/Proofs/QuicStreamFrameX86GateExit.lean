import Proofs.QuicStreamFrameLocal
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86GateStores

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {t : Cpu}

open Quic.StreamFree.Registered (wordAt)

structure AfterGate (a : Invocation os) (t : Cpu) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + 74
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    (saved a.initial)
  result : wordAt (bytes t.mem) (localPtr os.profile a.b 120) = decision a.b
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  stream : t.regs.rbp = a.b.stream
  request : t.regs.r13 = a.b.request
  packet : t.regs.rbx = a.b.packet
  output : t.regs.r12 = a.b.output
  report : t.regs.r14 = a.b.report
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

theorem gateExit (e : Loaded l a) (h : LiveGate a s) (done : GatePost a s t) :
    AfterGate a t := by
  have g := e.geometry
  obtain ⟨frame,bank⟩ := gateStores e h
  have fresh : ∀ d ∈ (saved a.initial).map Prod.fst,
      bodyStart os.profile + 128 ≤ d ∨ d+8 ≤ bodyStart os.profile + 120 := by
    cases os <;> simp [saved,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  let u := {s with mem := MayElicit.X86Frame.afterRing s}
  have store : t.mem = u.mem.writeSize .q (localPtr os.profile a.b 120) (decision a.b) := by
    rw [← h.arg4];exact done.memory
  obtain ⟨f,mem⟩ := store_at e (s := u) (t := t) frame g.outWrite store
  obtain ⟨kept,output⟩ := bank.tail.lastWord g fresh mem
  obtain ⟨live,sp,pc,abi⟩ := done.returned
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  simp only [MayElicit.X86Frame.abi,Quic.RingFree.X86_64.nonvolatile,
    Quic.RingFree.X86_64.ambient,Prod.mk.injEq] at abi
  obtain ⟨⟨bx,bp,r12,r13,r14,r15⟩,fs,gs,xmm,mx,mm,df⟩ := abi
  refine ⟨f,pc.trans h.returning,kept,output,top,r15.trans h.arena,bp.trans h.stream,
    r13.trans h.request,bx.trans h.packet,r12.trans h.output,r14.trans h.report,live,
    df.trans h.direction,?_⟩
  rw [← h.ambient]
  simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mm]

end Quic.StreamFrame.X86_64
