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

/-- Loader and platform resources for an incoming ACK call. Register,
    argument, cursor and incoming edge facts are established by the parser. -/
structure RecoveryAccess (a : Invocation) where
  aligned : a.b.entry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access a.b.ret 0 = 0#1
  wrapper : readsImage (mappedRead a.physical a.initial) a.b.entry (fetchImage .linuxRV)
  executable : ∀ v, Executable .linuxRV a.b v → a.executable v
  readable : ∀ v, Readable .linuxRV a.b v → a.readable v
  protectedCode : ∀ v, Executable .linuxRV a.b v ∨ a.b.args.Contains v ∨ a.b.pairs.Contains v →
    a.footprint (a.physical v).toNat
  live : ∀ s, PlatformFrame a s →
    s.regs.get? .misa = some 0x800000000014112d#64 ∧
    s.regs.get? .senvcfg = some 0#64 ∧ s.regs.get? .menvcfg = some 0#64 ∧
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, (∀ r, ¬ platformReg r → a.initial.regs.get? r = s.regs.get? r) →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  writeInjective : ∀ v q n, canWrite a.b v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v n, canWrite a.b v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v n, canWrite a.b v n →
    ∀ i < n, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  reads : ∀ s, PlatformFrame a s → ∀ v n, canRead a.b v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, PlatformFrame a s → ∀ v n, canWrite a.b v n →
    StoreGrant s v (a.physical v) n
  words : ∀ s, PlatformFrame a s → ∀ v, canWrite a.b v 8 → OrdinaryWordWrite s v (a.physical v)
  byteStores : ∀ s, PlatformFrame a s → ∀ v, canWrite a.b v 1 →
    OrdinaryByteWrite s v (a.physical v)
  wrapperFetch : ∀ s, PlatformFrame a s → ∀ off ∈ rvSites,
    InitialFetchGranules (mapping a s) s (a.b.entry + BitVec.ofNat 64 off)
      (halfword off) (halfword (off + 2))
  code : Code a
  gone : GoneEnv a
  detect : DetectEnv a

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

structure RecoveryMap (a : Invocation) where
  b : OnAck.Registered.Buffers
  layout : RecoveryLayout .linuxRV a.b b
  ret : b.ret = resume a.b .recover
  calls : OnAck.Registered.Calls .linuxRV
  nested : OnAck.Registered.Resolved (a.calls (recoverSite .linuxRV)) calls
  targets : ∀ i, b.child (OnAck.Registered.callSite i).kind = (calls i).actualEntry
  geometry : OnAck.Registered.Geometry .linuxRV b
  footprint : Nat → Prop
  protect : ∀ n, a.footprint n → footprint n
  align : (a.b.child .recovery).toNat%4 = 0

def RecoveryMap.invokeAt (z : RecoveryMap a) (s : RAMMachine) : Quic.OnAck.RISCV64.Invocation :=
  ⟨s,a.calls (recoverSite .linuxRV),z.calls,z.b,a.physical,a.executable,a.readable,z.footprint⟩

structure Recovery (a : Invocation) extends RecoveryMap a where
  grant : ∀ s, CallFrame a s → Quic.OnAck.RISCV64.RecoveryAccess (toRecoveryMap.invokeAt s)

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
