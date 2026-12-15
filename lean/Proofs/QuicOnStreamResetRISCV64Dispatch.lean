import Proofs.QuicOnStreamResetMemory
import Expected.QuicOnStreamResetRISCV64
import Proofs.QuicStreamResetLocalRISCV64

noncomputable section
namespace Quic.OnStreamReset.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

open Quic.StreamResetLocal.Registered (arena errorOf streamOf publicKey)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure Arrival (d : Data .linuxRV) (pa : Address → Address) (protectedSet : Nat → Prop) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some d.reset.actualEntry
  sp : s.regs.get? .x2 = some d.buffers.sp
  arg0 : s.regs.get? .x10 = some d.buffers.state
  arg1 : s.regs.get? .x11 = some d.buffers.offset
  arg2 : s.regs.get? .x12 = some d.buffers.error
  returning : s.regs.get? .x1 = some d.buffers.ret
  stackAligned : d.buffers.sp.toNat % 16 = 0
  services : ∃ links, StreamResetLocal.RISCV64.Services d s pa protectedSet links

structure Visit {d : Data .linuxRV} {m : Bytes}
    (a : Resources d m) (pa : Address → Address) (protectedSet : Nat → Prop) (s : RAMMachine) (ys : List Event) (t : RAMMachine) : Prop where
  proof : ∃ i : StreamResetLocal.RISCV64.Invocation, i.initial = s ∧ i.args = d.buffers ∧
    i.physical = pa ∧ i.footprint = protectedSet ∧
    StreamResetLocal.RISCV64.Ready i.caller i ∧ StreamResetLocal.RISCV64.run i.caller i ys (i,t) ∧
    StreamResetLocal.RISCV64.allCalls i.caller i ys t ∧ ∃ live, publicKey i.input = key a live
  steps : StreamResetLocal.RISCV64.FullSteps d.buffers.entry d.buffers.dropEntry
    (d.buffers.receiver .linuxRV).entry d.buffers.heapEntry ys s t
  pc : t.regs.get? .PC = some d.buffers.ret
  exactResult : Exact a (HeapFree.RISCV64.mappedBytesView pa t)
  bound : ys.length ≤ 128 + 2424 * (a.tx.length + a.rx.length)
  status : t.regs.get? .x10 = some 0
  stable : StreamResetLocal.RISCV64.Stable protectedSet s t

theorem dispatch {d : Data .linuxRV} {m : Bytes}
    (a : Resources d m) {pa : Address → Address} {protectedSet : Nat → Prop} {s : RAMMachine} (loans : Loans d) (b : Arrival d pa protectedSet s)
    (live : d.d.v.answer ≠ 0)
    (view : ∀ i < d.d.b.size, arena (HeapFree.RISCV64.mappedBytesView pa s) d.buffers i = arena m d.buffers i)
    (word : streamOf (HeapFree.RISCV64.mappedBytesView pa s) d.buffers = d.d.v.answer.toNat)
    (error : errorOf (HeapFree.RISCV64.mappedBytesView pa s) d.buffers = errorOf m d.buffers) :
    ∃ ys t, Visit a pa protectedSet s ys t := by
  obtain ⟨links,z⟩ := b.services
  obtain ⟨input,k,tx,rx,back⟩ := transfer a live view word error
  let i : StreamResetLocal.RISCV64.Invocation :=
    ⟨s,d.reset,d.drop,d.heap,d.buffers,pa,protectedSet,input⟩
  have ready : StreamResetLocal.RISCV64.Ready d.reset i := by
    exact ⟨⟨rfl,
      b.sp,
      b.arg0,
      b.arg1,
      b.arg2,
      rfl,
      b.pc,
      b.returning,
      loans.links,
      z.incoming,
      loans.geometry,
      b.stackAligned,
      z.codeAligned,
      z.returnAligned,
      z.wrapperCode,
      z.codeProtected,
      z.live,
      z.translation,
      z.wrapperFetch,
      z.writeInjective,
      z.writeLinear,
      z.writesApart,
      z.loads,
      z.stores⟩,
      links,z.nested_site,
      z.nested_dispatch,
      z.nested_codeAligned,
      z.nested_returnAligned,
      z.nested_wrapperCode,
      z.nested_calleeCode,
      z.nested_codeProtected,
      z.nested_wrapperFetch,
      z.nested_calleeFetch,
      z.nested_writeInjective,
      z.nested_writeLinear,
      z.nested_writesApart,
      z.nested_loads,
      z.nested_stores,
      z.nested_rxCodeAligned,
      z.nested_rxReturnAligned,
      z.nested_rxReceiverCode,
      z.nested_rxProtectedCode,
      z.nested_rxReceiverFetch,
      z.nested_rxWriteInjective,
      z.nested_rxWriteLinear,
      z.nested_rxWritesApart,
      z.nested_rxLoads,
      z.nested_rxStores⟩
  obtain ⟨ys,t,run⟩ := StreamResetLocal.RISCV64.total ready
  refine ⟨ys,t,⟨i,rfl,rfl,rfl,rfl,ready,run.path,run.calls,live,k⟩,run.path.2.1,run.path.2.2,
    back _ run.result,?_,run.register,run.abi.2⟩
  rw [← tx,← rx]
  exact run.bound

end Quic.OnStreamReset.RVBody
