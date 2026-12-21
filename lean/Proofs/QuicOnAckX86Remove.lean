import Proofs.QuicOnAckX86ResumeScan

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


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {n : Address}

open Quic.DetectLoss.Registered (Ring)

def removeLog (α : Type) (a : Invocation os) (log : RecordGone.X86_64.History) :=
  (offsetsLog a.b).map Observation.step ++
    ((prepareGoneLog os.profile a.b).map Observation.step ++
    (goneRoute α a log ++ (resumeScanLog a.b).map Observation.step))

theorem remove (e : Loaded l a) (code : GoneImage a) (y : GoneEnv a) (rest : Children Cpu)
    {ring : Ring} {count i : Nat} {row : Receipt} (data : Retirement a.b u ring count i row)
    (supply : FrameSupply a.b (ring.slot i) u)
    (h : Indexed a q k m u z n s 513)
    (ptr : s.regs.rax = slotPtr a.b ring i) :
    ∃ log w t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      (removeLog rest.Log a log) s t ∧
      Indexed a q k m w z n t 323 ∧
      (∃ out, w = overlay a.b u out) ∧ Retired a.b (ring.slot i) u w ∧
      GoneShown os a.b (ring.slot i) u log ∧
      log.count ≤ 160 + 6 * (2240 + 2448 * a.b.extent) := by
  obtain ⟨s₁,first,ready,conn,off⟩ := offsets e h (v := BitVec.ofNat 64 (ring.slot i)) ptr
  obtain ⟨s₂,second,act,bank,stateArg,arg⟩ := prepareGone e ready conn off
  obtain ⟨log,s₃,call,back,effect,shown,limit⟩ := throughGone (k := k) (m := m) (z := z) (n := n)
    e code y rest data supply act bank stateArg arg
  obtain ⟨t,last,done⟩ := resumeScan e back
  exact ⟨log,_,t,.append (.block first (offsetsScope e)) (.append (.block second (prepareGoneScope e))
    (.append call (.block last (resumeScanScope e)))),done,⟨_,rfl⟩,effect,shown,limit⟩

end Quic.OnAck.X86_64
