import Proofs.QuicOnAckRISCV64ThroughTimer
import Expected.QuicFrameAckRISCV64RecoveryGrant
import Proofs.QuicFrameAckRISCV64Issue
import Proofs.QuicFrameAckRecoveryLayout
import Expected.QuicOnAckRISCV64AllCalls

noncomputable section
namespace Quic.OnAck.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

open Quic.RISCV64.WordRAM

end Quic.OnAck.RISCV64

namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (submem)
open Quic.Baseline (Region)

variable {s : RAMMachine} {m : Bytes} {xs ys : Slots}

theorem recoveryLoaded (e : Loaded l a) (z : Recovery a)
    (h : Launched a m xs ys .recover s)
    (arena : HasWord s 10 (a.b.arena))
    (request : HasWord s 11 (cell .linuxRV a.b (ackAt .linuxRV)))
    (ranges : HasWord s 12 (a.b.work+128)) :
    Quic.OnAck.RISCV64.Loaded (a.calls (recoverSite .linuxRV)) (z.invokeAt s) := by
  have layout := z.layout
  have g := e.geometry
  let env := z.grant s h.frame
  have entry : z.b.entry = (a.calls (recoverSite .linuxRV)).actualEntry :=
    layout.entry.trans (Call.recover.target e.located)
  have ret : z.b.ret = OnAck.Registered.continuation (a.calls (recoverSite .linuxRV)) :=
    z.ret.trans (resume_eq e .recover)
  refine ⟨rfl,z.nested,⟨entry,ret,z.targets⟩,z.geometry,?_,?_,?_,?_,?_,?_,?_,?_,
    env.aligned,env.returnAligned,env.wrapper,env.executable,
    env.readable,env.protectedCode,env.live,env.translation,
    env.writeInjective,env.writeLinear,env.writesApart,env.reads,
    env.stores,env.words,env.byteStores,env.wrapperFetch⟩
  · exact h.pc.trans (congrArg some layout.entry.symm)
  · exact (show s.regs.get? .x2 = some (childSP .linuxRV a.b) from h.sp).trans
      (congrArg some layout.sp.symm)
  · exact h.link.trans (congrArg some z.ret.symm)
  · exact (show s.regs.get? .x10 = some a.b.arena from arena).trans (congrArg some layout.arena.symm)
  · exact (show s.regs.get? .x11 = some (cell .linuxRV a.b (ackAt .linuxRV)) from request).trans
      (congrArg some layout.request.symm)
  · exact (show s.regs.get? .x12 = some (a.b.work+128) from ranges).trans (congrArg some layout.addr.symm)
  · exact fun r hr => h.frame.present r hr (e.registers r hr)
  · apply recoveryBinding layout g e.incoming.1 e.located e.link
    · intro n hn
      have hit := inside_offset g.code (d := n) (w := 1) hn (by decide)
      have same := h.frame.ram _ (e.protectedCode (a.b.entry + BitVec.ofNat 64 n)
        (.inl (submem hit (by simp [Region.Contains,Buffers.code]))))
      change mappedRead a.physical s _ = _
      unfold mappedRead
      rw [← same]
      exact e.wrapper n hn
    · intro v n hv i hi
      exact e.executable _ (offset_in g.code hv hi)

end Quic.FrameAck.RISCV64
