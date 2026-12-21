import Proofs.QuicOnAckRISCV64HasEvidence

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

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


theorem unwind (e : Loaded l a) (h : Sweep l a q k m u z s 720) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((endLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        (bytes a t) v.toNat = u v.toNat := by
  have words : Saved .linuxRV a.b (bytes a s) (saved a.initial) := by
    refine ⟨fun d w mem => h.bank.value _ _ ?_⟩
    unfold localSlots
    split <;> simp [stageSlots,frozen,mem]
  obtain ⟨t,last,abi,status,same⟩ := finish e (ending h.active words) c
  exact ⟨t,last,abi,status,by rw [same];exact h.bank.outside⟩

def duplicateLog (a : Invocation) := anyEvidenceLog a.b ++ endLog a.b

theorem duplicate (e : Loaded l a) (h : Sweep l a q k m u z s 456) (zero : z.flags = 0)
    (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((duplicateLog a).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        (bytes a t) v.toNat = u v.toNat := by
  obtain ⟨v,gate,ready⟩ := anyEvidence e h
  rw [if_pos zero] at ready
  obtain ⟨t,last,result⟩ := unwind e ready c
  rw [duplicateLog,List.map_append]
  exact ⟨t,.append (.block gate (anyEvidenceScope e)) last,result⟩

end Quic.OnAck.RISCV64
