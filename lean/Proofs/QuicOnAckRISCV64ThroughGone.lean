import Proofs.QuicOnAckRISCV64ThroughRecord
import Proofs.QuicOnAckRISCV64GoneShown
import Proofs.QuicOnAckRISCV64PrepareGone

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.DetectLoss.Registered (Ring)

def goneRoute (α : Type) (a : Invocation) (log : RecordGone.RISCV64.History) :
    List (Observation (Sum SpaceLog (Sum RecordLog (Sum RecordGone.RISCV64.History α)))) :=
  [Observation.step (callEvent a.b .retire),.nested .gone (.inr (.inr (.inl log)))]

theorem throughGone (e : Loaded l a) (code : GoneImage a) (y : GoneEnv a) (rest : Children RAMMachine)
    {q : Request} {k : SpaceID} {m u : Bytes} {z : Evidence} {n : Address}
    {ring : Ring} {count i : Nat} {row : Receipt} (data : Retirement a.b u ring count i row)
    (supply : FrameSupply a.b (ring.slot i) u)
    (act : Active l a q s (callOffset .retire))
    (bank : Installed .linuxRV a.b u (bytes a s)
      (goneSlots .linuxRV a.b (BitVec.ofNat 64 (ring.slot i)) (scanSlots a q k m z n)))
    (stateArg : HasWord s 10 a.b.arena) (arg : HasWord s 11 (recordIn .linuxRV a.b))
    (index : HasWord s 22 n) (batch : HasWord s 23 z.flags) (selected : HasWord s 24 (k.ptr a.b)) :
    ∃ log t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      (goneRoute rest.Log a log) s t ∧
      Indexed l a q k m (overlay a.b u (bytes a t)) z n t 454 ∧
      Retired a.b (ring.slot i) u (overlay a.b u (bytes a t)) ∧
      GoneShown a.b (ring.slot i) u log ∧
      log.count ≤ 160 + 6 * (2240 + 2448 * a.b.extent) := by
  let start := callStep l.actualEntry (callOffset .retire) (a.b.child .gone) s
  obtain ⟨edge,child⟩ := enterGone e code act bank stateArg arg
  obtain ⟨log,t,run,b,ctx,done⟩ := child.execute e (data.input e.geometry child.bank supply) code y
  obtain ⟨back,limit⟩ := child.back e ctx done
  have call : Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      [.nested .gone (.inr (.inr (.inl log)))] start t :=
    .call .gone (Call.retire.present .linuxRV) child.pc run.raw run (fun _ h => run.unique h)
  have effect := back.effect
  have shown := child.shown e ctx done
  rw [data.ring.position e.geometry data.index] at effect shown
  refine ⟨log,t,.append (.block edge (callScope e .retire)) call,?_,effect,shown,limit⟩
  have pc : t.regs.get? .PC = some (address l.actualEntry 454) := by
    rw [address,← e.located.entry];exact back.pc
  have keep (j : Nat) (w : Address) (src : HasWord start j w)
      (ok : ¬ RecordGone.RISCV64.scratchReg (xreg j)) : HasWord t j w := by
    unfold HasWord
    rw [← back.regs _ ok]
    exact src
  exact ⟨⟨⟨⟨pc,back.frame⟩,back.sp,
    keep _ _ (act.arena.callKeep (by decide)) (by unfold RecordGone.RISCV64.scratchReg;decide),
    keep _ _ (act.ranges.callKeep (by decide)) (by unfold RecordGone.RISCV64.scratchReg;decide),
    keep _ _ (act.space.callKeep (by decide)) (by unfold RecordGone.RISCV64.scratchReg;decide),
    keep _ _ (act.count.callKeep (by decide)) (by unfold RecordGone.RISCV64.scratchReg;decide),
    keep _ _ (act.delay.callKeep (by decide)) (by unfold RecordGone.RISCV64.scratchReg;decide),
    keep _ _ (act.connection.callKeep (by decide)) (by unfold RecordGone.RISCV64.scratchReg;decide)⟩,
    back.bank,
    keep _ _ (batch.callKeep (by decide)) (by unfold RecordGone.RISCV64.scratchReg;decide),
    keep _ _ (selected.callKeep (by decide)) (by unfold RecordGone.RISCV64.scratchReg;decide)⟩,
    keep _ _ (index.callKeep (by decide)) (by unfold RecordGone.RISCV64.scratchReg;decide)⟩

end Quic.OnAck.RISCV64
