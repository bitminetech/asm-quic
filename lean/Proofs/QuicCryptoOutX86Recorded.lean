import Proofs.QuicCryptoOutX86TLSReply
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Recorded (a : Invocation os) (t : Cpu) : Prop where
  base : Base a t 179
  held : Held a t
  data : Mirror a.b.extent (view (bytes t.mem) a.b.state) (recorded a.x)
  good : a.x.Proceed

theorem TLSReply.framed (e : Loaded load a) (k : Transfer a s) (h : TLSReply a s t) :
    Framed a t := by
  have l := e.input.leases e.geometry
  apply k.frame.extend
  intro v hv
  have eq := h.output.outside l k.args.good e.geometry (v := v) (fun hit => hv (.inl hit))
  change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat at eq
  rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address] at eq
  exact congrArg UInt8.toBitVec eq

theorem TLSReply.resume (e : Loaded load a) (k : Transfer a s) (h : TLSReply a s t) :
    Recorded a t := by
  have frame := h.framed e k
  have bank := h.bank e k
  have post := h.recordedData e k
  have c := k.held
  have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    unfold Quic.HeapFree.X86_64.ambient
    have fs : t.fsBase = s.fsBase := by have q := congrArg Cpu.fsBase h.core;exact q
    have gs : t.gsBase = s.gsBase := by have q := congrArg Cpu.gsBase h.core;exact q
    have xmm : t.xmm = s.xmm := by have q := congrArg Cpu.xmm h.core;exact q
    have mxcsr : t.mxcsr = s.mxcsr := by have q := congrArg Cpu.mxcsr h.core;exact q
    have mmx : t.mmx = s.mmx := by have q := congrArg Cpu.mmx h.core;exact q
    rw [fs,gs,xmm,mxcsr,mmx,h.df]
  have kept : Held a t := by
    refine ⟨bank,?_,?_,?_,?_,ambient.trans c.ambient,?_,?_⟩
    · exact (show t.regs.rbx = s.regs.rbx from by have z := congrArg (fun v : Cpu => v.regs.rbx) h.core;exact z).trans c.state
    · exact (show t.regs.r13 = s.regs.r13 from by have z := congrArg (fun v : Cpu => v.regs.r13) h.core;exact z).trans c.msg
    · exact (show t.regs.r12 = s.regs.r12 from by have z := congrArg (fun v : Cpu => v.regs.r12) h.core;exact z).trans c.slot
    · exact (show t.regs.rbp = s.regs.rbp from by have z := congrArg (fun v : Cpu => v.regs.rbp) h.core;exact z).trans c.tls
    · exact (show t.regs.r14 = s.regs.r14 from by have z := congrArg (fun v : Cpu => v.regs.r14) h.core;exact z).trans c.r14
    · exact (show t.regs.r15 = s.regs.r15 from by have z := congrArg (fun v : Cpu => v.regs.r15) h.core;exact z).trans c.r15
  refine ⟨kept.base ⟨h.pc,h.live,frame⟩ ?_,kept,post,k.args.good⟩
  rw [h.sp,k.sp,TlsAppend.atOffset]
  exact BitVec.sub_add_cancel _ _

end Quic.CryptoOut.X86_64
