import Proofs.QuicOnAckRISCV64ResumeScan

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


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {n : Address}

open Quic.DetectLoss.Registered (Ring)

def removeLog (α : Type) (a : Invocation) (log : RecordGone.RISCV64.History) :=
  (offsetsLog a.b).map Observation.step ++
    ((prepareGoneLog a.b).map Observation.step ++
    (goneRoute α a log ++ (resumeScanLog a.b).map Observation.step))

theorem remove (e : Loaded l a) (code : GoneImage a) (y : GoneEnv a) (rest : Children RAMMachine)
    {ring : Ring} {count i : Nat} {row : Receipt} (data : Retirement a.b u ring count i row)
    (supply : FrameSupply a.b (ring.slot i) u)
    (h : Indexed l a q k m u z n s 430)
    (ptr : HasWord s 10 (slotPtr a.b ring i)) :
    ∃ log w t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      (removeLog rest.Log a log) s t ∧
      Indexed l a q k m w z n t 274 ∧
      (∃ out, w = overlay a.b u out) ∧ Retired a.b (ring.slot i) u w ∧
      GoneShown a.b (ring.slot i) u log ∧
      log.count ≤ 160 + 6 * (2240 + 2448 * a.b.extent) := by
  obtain ⟨s₁,first,ready,conn,off⟩ := offsets e h (v := BitVec.ofNat 64 (ring.slot i)) ptr
  obtain ⟨s₂,second,act,bank,stateArg,arg,index,batch,selected⟩ := prepareGone e ready conn off
  obtain ⟨log,s₃,call,back,effect,shown,limit⟩ := throughGone (k := k) (m := m) (z := z) (n := n)
    e code y rest data supply act bank stateArg arg index batch selected
  obtain ⟨t,last,done⟩ := resumeScan e back
  exact ⟨log,_,t,.append (.block first (offsetsScope e)) (.append (.block second (prepareGoneScope e))
    (.append call (.block last (resumeScanScope e)))),done,⟨_,rfl⟩,effect,shown,limit⟩

end Quic.OnAck.RISCV64
