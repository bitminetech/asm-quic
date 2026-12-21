import Proofs.QuicOnAckRISCV64ThroughSample
import Proofs.QuicOnAckRISCV64DetectShown
import Proofs.QuicOnAckRISCV64PrepareDetect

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

abbrev DetectTrace (α : Type) := SampleTrace (Sum DetectLog α)

def detectRoute (α : Type) (a : Invocation) (log : DetectLog) : DetectTrace α :=
  [Observation.step (callEvent a.b .detect),.nested .detect (.inr (.inr (.inr (.inr (.inl log)))))]

theorem throughDetect (e : Loaded l a) (code : DetectImage a) (y : GoneEnv a)
    (env : DetectEnv a) (rest : Children RAMMachine)
    {q : Request} {k : SpaceID} {m u : Bytes} {z : Evidence}
    {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input}
    (node : NodeTable a.b u) (space : x.space = q.space.toNat) (valid : x.space ≤ 2)
    (data : DetectInput .linuxRV a.b x ring u) (view : RingView a.b u ring count)
    (act : Active l a q s (callOffset .detect))
    (bank : Installed .linuxRV a.b u (bytes a s)
      (detectSlots .linuxRV a.b q.space (localSlots a q k m z)))
    (stateArg : HasWord s 10 a.b.arena) (arg : HasWord s 11 (detectArg .linuxRV a.b))
    (batch : HasWord s 23 z.flags) (selected : HasWord s 24 (k.ptr a.b)) :
    ∃ log t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env rest)))))
      (detectRoute rest.Log a log) s t ∧
      Sweep (origin := t) l a q k m (overlay a.b u (bytes a t)) z t 542 ∧
      Detected a.b x u (overlay a.b u (bytes a t)) ∧
      RingView a.b (overlay a.b u (bytes a t)) ring count ∧
      DetectShown a.b x ring u log ∧
      DetectLoss.Machine.RISCV64.count log ≤ DetectLoss.Registered.budget (detectBuffers .linuxRV a.b) x := by
  let start := callStep l.actualEntry (callOffset .detect) (a.b.child .detect) s
  obtain ⟨edge,child⟩ := enterDetect e code act bank stateArg arg
  obtain ⟨b,log,t,done⟩ := child.execute e code env node space data
  have back := child.back e done
  have call : Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env rest)))))
      [.nested .detect (.inr (.inr (.inr (.inr (.inl log)))))] start t :=
    .call .detect (Call.detect.present .linuxRV) child.pc done.raw done.run (fun _ h => done.run.unique h)
  have after := child.bank.afterDetector e.geometry node space valid data view done.effect
  refine ⟨log,t,.append (.block edge (callScope e .detect)) call,?_,after.1,after.2,
    ⟨a,env,start,b,t,rfl,child.bank.relative e.geometry,done⟩,done.bound⟩
  have pc : t.regs.get? .PC = some (address l.actualEntry 542) := by
    rw [address,← e.located.entry];exact back.pc
  have keep (j : Nat) (w : Address) (src : HasWord start j w)
      (ok : ¬ DetectLoss.Machine.RISCV64.scratchReg (xreg j)) : HasWord t j w := by
    unfold HasWord
    rw [← back.regs _ ok]
    exact src
  exact ⟨⟨⟨pc,back.frame⟩,back.sp,
    keep _ _ (act.arena.callKeep (by decide)) (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide),
    keep _ _ (act.ranges.callKeep (by decide)) (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide),
    keep _ _ (act.space.callKeep (by decide)) (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide),
    keep _ _ (act.count.callKeep (by decide)) (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide),
    keep _ _ (act.delay.callKeep (by decide)) (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide),
    keep _ _ (act.connection.callKeep (by decide)) (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide)⟩,
    back.bank,
    keep _ _ (batch.callKeep (by decide)) (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide),
    keep _ _ (selected.callKeep (by decide)) (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide)⟩

end Quic.OnAck.RISCV64
