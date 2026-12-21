import Proofs.QuicOnAckX86ThroughRecord
import Proofs.QuicOnAckX86GoneShown
import Proofs.QuicOnAckX86PrepareGone

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.DetectLoss.Registered (Ring)

def goneRoute (α : Type) (a : Invocation os) (log : RecordGone.X86_64.History) :
    List (Observation (Sum SpaceLog (Sum RecordLog (Sum RecordGone.X86_64.History α)))) :=
  [Observation.step (callEvent os.profile a.b .retire),.nested .gone (.inr (.inr (.inl log)))]

theorem throughGone (e : Loaded l a) (code : GoneImage a) (y : GoneEnv a) (rest : Children Cpu)
    {q : Request} {k : SpaceID} {m u : Bytes} {z : Evidence} {n : Address}
    {ring : Ring} {count i : Nat} {row : Receipt} (data : Retirement a.b u ring count i row)
    (supply : FrameSupply a.b (ring.slot i) u)
    (act : Active a q s (callOffset .retire))
    (bank : Installed os.profile a.b u (bytes s.mem)
      (goneSlots os.profile a.b (BitVec.ofNat 64 (ring.slot i)) (scanSlots a q k m z n)))
    (stateArg : s.regs.rdi = a.b.arena) (arg : s.regs.rsi = recordIn os.profile a.b) :
    ∃ log t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      (goneRoute rest.Log a log) s t ∧
      Indexed a q k m (overlay a.b u (bytes t.mem)) z n t 554 ∧
      Retired a.b (ring.slot i) u (overlay a.b u (bytes t.mem)) ∧
      GoneShown os a.b (ring.slot i) u log ∧
      log.count ≤ 160 + 6 * (2240 + 2448 * a.b.extent) := by
  let start := invoke a.b .retire s
  obtain ⟨edge,child⟩ := enterGone e code act bank stateArg arg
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
    (back.regs .r15 (by unfold HeapFree.X86_64.preserved;decide)).trans act.arena,
    (back.regs .r12 (by unfold HeapFree.X86_64.preserved;decide)).trans act.ranges,
    (back.regs .rbp (by unfold HeapFree.X86_64.preserved;decide)).trans act.space,
    (back.regs .r13 (by unfold HeapFree.X86_64.preserved;decide)).trans act.count,
    (back.regs .rbx (by unfold HeapFree.X86_64.preserved;decide)).trans act.connection,
    back.live,back.direction,back.saved.trans act.ambient⟩,
    back.bank.drop⟩,back.bank.value _ _ List.mem_cons_self⟩

end Quic.OnAck.X86_64
