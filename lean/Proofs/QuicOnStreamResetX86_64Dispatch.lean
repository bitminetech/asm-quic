import Proofs.QuicOnStreamResetMemory
import Expected.QuicOnStreamResetX86_64
import Proofs.QuicStreamResetLocalX86

namespace Quic.OnStreamReset.X86_64
open X86
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)
open Quic.Baseline (Address)
open Quic.StreamResetLocal.Registered (arena errorOf streamOf publicKey)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure Arrival {p : Profile} (d : Data p) (s : Cpu) : Prop where
  pc : s.rip = d.reset.actualEntry
  sp : s.regs.rsp = d.buffers.sp
  arg0 : s.regs.rdi = d.buffers.state
  arg1 : s.regs.rsi = d.buffers.offset
  arg2 : s.regs.rdx = d.buffers.error
  live : s.ms = none
  ret : s.mem.readSize .q d.buffers.sp = d.buffers.ret
  directionClear : s.flags.df = false
  stackAligned : s.regs.rsp.toNat % 16 = 8
  services : ∃ links, StreamResetLocal.X86_64.Services d s links

structure Visit (os : StreamResetLocal.X86_64.OS) {p : Profile} {d : Data p} {m : Bytes}
    (a : Resources d m) (s : Cpu) (ys : List Event) (t : Cpu) : Prop where
  proof : ∃ i : StreamResetLocal.X86_64.Invocation os, i.initial = s ∧ i.args = d.buffers ∧
    StreamResetLocal.X86_64.Ready i.caller i ∧ StreamResetLocal.X86_64.run i.caller i ys t ∧
    StreamResetLocal.X86_64.allCalls i.caller i ys t ∧ ∃ live, publicKey i.input = key a live
  steps : StreamResetLocal.X86_64.FullSteps d.buffers.entry d.buffers.dropEntry
    (d.buffers.receiver p).entry d.buffers.heapEntry ys s t
  pc : t.rip = d.buffers.ret
  exactResult : Exact a (StreamResetLocal.X86_64.bytes t.mem)
  bound : ys.length ≤ 128 + 2424 * (a.tx.length + a.rx.length)
  status : t.regs.rax = 0
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  regs : ∀ i, HeapFree.X86_64.preserved i → t.regs.get i = s.regs.get i
  ambient : HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s
  memory : StreamDropRx.X86_64.MemoryFrame (fun v => ¬ Reset.untouched p d.buffers v) s.mem t.mem

theorem dispatch (os : StreamResetLocal.X86_64.OS) {p : Profile} (same : os.profile = p) {d : Data p} {m : Bytes}
    (a : Resources d m) {s : Cpu} (loans : Loans d) (b : Arrival d s)
    (live : d.d.v.answer ≠ 0)
    (view : ∀ i < d.d.b.size, arena (StreamResetLocal.X86_64.bytes s.mem) d.buffers i = arena m d.buffers i)
    (word : streamOf (StreamResetLocal.X86_64.bytes s.mem) d.buffers = d.d.v.answer.toNat)
    (error : errorOf (StreamResetLocal.X86_64.bytes s.mem) d.buffers = errorOf m d.buffers) :
    ∃ ys t, Visit os a s ys t := by
  subst p
  obtain ⟨links,z⟩ := b.services
  obtain ⟨input,k,tx,rx,back⟩ := transfer a live view word error
  let i : StreamResetLocal.X86_64.Invocation os :=
    ⟨s,d.reset,d.drop,d.heap,d.buffers,d.d.w.readable,d.d.w.exclusive,d.d.w.executable,input⟩
  have ready : StreamResetLocal.X86_64.Ready d.reset i := by
    exact ⟨⟨rfl,
      b.sp,
      b.arg0,
      b.arg1,
      b.arg2,
      b.ret,
      b.pc,
      b.live,
      loans.links,
      z.incoming,
      rfl,
      z.wrapperImage,
      loans.geometry,
      b.stackAligned,
      b.directionClear,
      z.codeExecutable,
      z.canonicalChild,
      z.canonicalReturn,
      z.readable,
      z.writable⟩,
      links,z.nested_site,
      z.nested_dispatch,
      z.nested_wrapperImage,
      z.nested_calleeImage,
      z.nested_codeExecutable,
      z.nested_canonicalReceive,
      z.nested_readable,
      z.nested_writable,
      z.nested_rxReceiverCode,
      z.nested_rxCodeExecutable,
      z.nested_rxCanonicalReturn,
      z.nested_rxReadable,
      z.nested_rxWritable⟩
  obtain ⟨ys,t,run⟩ := StreamResetLocal.X86_64.total ready
  refine ⟨ys,t,⟨i,rfl,rfl,ready,run.path,run.calls,live,k⟩,run.path.1,run.path.2,
    back _ run.result,?_,run.status,run.abi.2.1,run.abi.2.2.1,run.abi.2.2.2.1,
    run.abi.2.2.2.2,run.memory⟩
  rw [← tx,← rx]
  exact run.bound

end Quic.OnStreamReset.X86_64
