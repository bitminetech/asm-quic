import Expected.QuicFramesOutRISCV64Platform
import Expected.QuicFramesOutAckCall
import Expected.QuicAckFrameRISCV64Machine
import Expected.QuicFramesOutRISCV64PutCall

noncomputable section
namespace Quic.FramesOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)

open Quic.RISCV64.WordRAM
def ackInvocation (a : Invocation) (calls : AckFrame.Registered.Calls .linuxRV)
    (s : RAMMachine) (footprint : Nat → Prop) : AckFrame.RISCV64.Invocation :=
  ⟨s,a.calls (ackSite .linuxRV),calls,(ackBuffers .linuxRV a.b (a.b.entry+170)),a.physical,footprint⟩

structure AckImage (a : Invocation) where
  text : AckText .linuxRV a.b
  calls : AckFrame.Registered.Calls .linuxRV
  link : AckFrame.Registered.Resolved (a.calls (ackSite .linuxRV)) calls
  target : ∀ i, a.b.child .varint = (calls i).actualEntry
  aligned : (a.b.child .ack).toNat % 4 = 0
  wrapper : readsImage (mappedRead a.physical a.initial) (a.b.child .ack)
    (AckFrame.Registered.fetchImage .linuxRV)
  fixed : ∀ v, (ackText .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  env : AckFrame.RISCV64.Environment (ackInvocation a calls a.initial a.footprint)
  wire : ∀ s, PlatformFrame a s → ∀ v n, (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) →
    v.toNat % n = 0 → inside a.b.wire v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ AckFrame.Registered.rvSites,
    InitialFetchGranules (AckFrame.RISCV64.mapping (ackInvocation a calls a.initial a.footprint) s)
      s (a.b.child .ack + BitVec.ofNat 64 off)
      (AckFrame.RISCV64.halfword off) (AckFrame.RISCV64.halfword (off + 2))

def ackFootprint (a : Invocation) (i : Nat) :=
  a.footprint i ∨ ∃ v, (Region.mk (scratchAt .linuxRV a.b 0) 24).Contains v ∧
    (a.physical v).toNat = i

abbrev AckLog := List (AckFrame.Registered.Observation AckFrame.RISCV64.CallLog)

def ackChildren (a : Invocation) (z : AckImage a) (rest : Children RAMMachine) :=
  withAck (α := AckLog) rest (fun s t =>
    let c := ackInvocation a z.calls s (ackFootprint a)
    AckFrame.Registered.First AckFrame.RISCV64.engine .linuxRV c.b
      (AckFrame.RISCV64.children (ackInvocation a z.calls a.initial a.footprint) z.env) s t)
    fun s t es =>
      let c := ackInvocation a z.calls s (ackFootprint a)
      ∃ (env : AckFrame.RISCV64.Environment c), ∃ job,
        env.protectedBytes = z.env.protectedBytes ∧
        AckFrame.RISCV64.Admitted (a.calls (ackSite .linuxRV)) ⟨c,env,job⟩ ∧
        AckFrame.Registered.Route AckFrame.RISCV64.engine .linuxRV c.b
          (AckFrame.RISCV64.children c env) es s t ∧
        AckFrame.Registered.cost AckFrame.RISCV64.charge es ≤ 4096

end Quic.FramesOut.RISCV64
