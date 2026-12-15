import Proofs.QuicOnStreamResetMemory
import Expected.QuicOnStreamResetARM64
import Proofs.QuicStreamResetLocalARM64

namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Lookup.ARM64 (reg)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)
open Quic.Baseline (Address)
open Quic.StreamResetLocal.Registered (arena errorOf streamOf publicKey)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure Arrival {p : Profile} (d : Data p) (s : State) : Prop where
  pc : s.pc = d.reset.actualEntry
  sp : s.sp = d.buffers.sp
  arg0 : reg s 0 = d.buffers.state
  arg1 : reg s 1 = d.buffers.offset
  arg2 : reg s 2 = d.buffers.error
  live : s.status = .Running
  returning : reg s 30 = d.buffers.ret
  stackAligned : s.sp.toNat % 16 = 0
  services : ∃ links, StreamResetLocal.ARM64.Services d s links

structure Visit (os : StreamResetLocal.ARM64.OS) {p : Profile} {d : Data p} {m : Bytes}
    (a : Resources d m) (s : State) (ys : List Event) (t : State) : Prop where
  proof : ∃ i : StreamResetLocal.ARM64.Invocation os, i.initial = s ∧ i.args = d.buffers ∧
    StreamResetLocal.ARM64.Ready i.caller i ∧ StreamResetLocal.ARM64.run i.caller i ys t ∧
    StreamResetLocal.ARM64.allCalls i.caller i ys t ∧ ∃ live, publicKey i.input = key a live
  steps : StreamResetLocal.ARM64.FullSteps d.buffers.entry d.buffers.dropEntry
    (d.buffers.receiver p).entry d.buffers.heapEntry ys s t
  pc : t.pc = d.buffers.ret
  exactResult : Exact a (StreamResetLocal.ARM64.bytes t.mem)
  bound : ys.length ≤ 128 + 2424 * (a.tx.length + a.rx.length)
  status : reg t 0 = 0
  sp : t.sp = s.sp
  live : t.status = .Running
  vectors : t.vregs = s.vregs
  regs : ∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = s.regs.read i
  memory : StreamDropRx.ARM64.MemoryFrame (fun v => ¬ Reset.untouched p d.buffers v) s.mem t.mem

theorem dispatch (os : StreamResetLocal.ARM64.OS) {p : Profile} (same : os.profile = p) {d : Data p} {m : Bytes}
    (a : Resources d m) {s : State} (loans : Loans d) (b : Arrival d s)
    (live : d.d.v.answer ≠ 0)
    (view : ∀ i < d.d.b.size, arena (StreamResetLocal.ARM64.bytes s.mem) d.buffers i = arena m d.buffers i)
    (word : streamOf (StreamResetLocal.ARM64.bytes s.mem) d.buffers = d.d.v.answer.toNat)
    (error : errorOf (StreamResetLocal.ARM64.bytes s.mem) d.buffers = errorOf m d.buffers) :
    ∃ ys t, Visit os a s ys t := by
  subst p
  obtain ⟨links,z⟩ := b.services
  obtain ⟨input,k,tx,rx,back⟩ := transfer a live view word error
  let i : StreamResetLocal.ARM64.Invocation os :=
    ⟨s,d.reset,d.drop,d.heap,d.buffers,input⟩
  have ready : StreamResetLocal.ARM64.Ready d.reset i := by
    exact ⟨⟨rfl,
      b.sp,
      b.arg0,
      b.arg1,
      b.arg2,
      rfl,
      b.pc,
      b.live,
      loans.links,
      z.incoming,
      b.returning,
      z.wrapperImage,
      loans.geometry,
      b.stackAligned,
      z.readable,
      z.writable⟩,
      links,z.nested_site,
      z.nested_dispatch,
      z.nested_wrapperImage,
      z.nested_calleeImage,
      z.nested_readable,
      z.nested_writable,
      z.nested_rxReceiverCode,
      z.nested_rxReadable,
      z.nested_rxWritable⟩
  obtain ⟨ys,t,run⟩ := StreamResetLocal.ARM64.total ready
  refine ⟨ys,t,⟨i,rfl,rfl,ready,run.path,run.calls,live,k⟩,run.path.1,run.path.2,
    back _ run.result,?_,run.status,run.abi.2.1,run.abi.2.2.1,run.abi.2.2.2.1,
    run.abi.2.2.2.2.1,⟨run.memory.outside,run.memory.perm,run.memory.readable⟩⟩
  rw [← tx,← rx]
  exact run.bound

end Quic.OnStreamReset.ARM64
