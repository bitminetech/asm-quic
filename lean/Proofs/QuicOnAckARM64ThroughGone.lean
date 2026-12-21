import Proofs.QuicOnAckARM64ThroughRecord
import Proofs.QuicOnAckARM64GoneShown
import Proofs.QuicOnAckARM64PrepareGone

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.DetectLoss.Registered (Ring)

def goneRoute (α : Type) (a : Invocation os) (log : RecordGone.ARM64.History) :
    List (Observation (Sum SpaceLog (Sum RecordLog (Sum RecordGone.ARM64.History α)))) :=
  [Observation.step (callEvent a.b .retire),.nested .gone (.inr (.inr (.inl log)))]

theorem throughGone (e : Loaded l a) (code : GoneImage a) (y : GoneEnv a) (rest : Children Arm64.State)
    {q : Request} {k : SpaceID} {m u : Bytes} {z : Evidence} {n : Address}
    {ring : Ring} {count i : Nat} {row : Receipt} (data : Retirement a.b u ring count i row)
    (supply : FrameSupply a.b (ring.slot i) u)
    (act : Active a q s (callOffset .retire))
    (bank : Installed os.profile a.b u (bytes s.mem)
      (goneSlots os.profile a.b (BitVec.ofNat 64 (ring.slot i)) (scanSlots a q k m z n)))
    (stateArg : reg s 0 = a.b.arena) (arg : reg s 1 = recordIn os.profile a.b)
    (index : reg s 24 = n) (batch : reg s 25 = z.flags) (selected : reg s 26 = k.ptr a.b) :
    ∃ log t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      (goneRoute rest.Log a log) s t ∧
      Indexed a q k m (overlay a.b u (bytes t.mem)) z n t 532 ∧
      Retired a.b (ring.slot i) u (overlay a.b u (bytes t.mem)) ∧
      GoneShown os a.b (ring.slot i) u log ∧
      log.count ≤ 160 + 6 * (2240 + 2448 * a.b.extent) := by
  let start := invoke a.b .retire s
  obtain ⟨edge,child⟩ := enterGone e act bank stateArg arg
  obtain ⟨log,t,run,b,ctx,done⟩ := child.execute e (data.input e.geometry child.bank supply) code y
  obtain ⟨back,limit⟩ := child.back e ctx done
  have call : Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      [.nested .gone (.inr (.inr (.inl log)))] start t :=
    .call .gone (Call.retire.present os.profile) (congrArg some child.pc) run.raw run (fun _ h => run.unique h)
  have effect := back.effect
  have shown := child.shown e ctx done
  rw [data.ring.position e.geometry data.index] at effect shown
  refine ⟨log,t,.append (.block edge (callScope e .retire)) call,?_,effect,shown,limit⟩
  exact ⟨⟨⟨back.frame,back.pc,back.sp,
    (back.regs 27 (by decide)).trans act.arena,
    (back.regs 21 (by decide)).trans act.ranges,
    (back.regs 20 (by decide)).trans act.space,
    (back.regs 22 (by decide)).trans act.count,
    (back.regs 23 (by decide)).trans act.delay,
    (back.regs 19 (by decide)).trans act.connection,
    back.live,back.saved.trans act.vectors,(back.regs 18 (by decide)).trans act.platform⟩,
    back.bank,
    (back.regs 25 (by decide)).trans batch,
    (back.regs 26 (by decide)).trans selected⟩,
    (back.regs 24 (by decide)).trans index⟩

end Quic.OnAck.ARM64
