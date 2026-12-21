import Proofs.QuicOnAckGrowthEffect
import Proofs.QuicOnAckRISCV64GrowthExecute

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt}



open Quic.StreamFree.Registered (written)
variable {origin : RAMMachine}
variable {f : Address}

theorem flagSlot (a : Invocation) (q : Request) (k : SpaceID) (m : Bytes) (z : Evidence) (n : Address) :
    (underusedSlot .linuxRV,snapshot a.b m) ∈ scanSlots a q k m z n := by
  unfold scanSlots localSlots
  split <;> simp [stageSlots,frozen,underusedSlot]

def growthValuesAt (c : CCAckedRFC.RISCV64.Context) : GrowthInput :=
  ⟨CCAcked.RISCV64.before c.body,CCAcked.RISCV64.sentWord c.body,
    CCAcked.RISCV64.ackedSize c.body,CCAckedRFC.RISCV64.underused c⟩

theorem AtGrowth.values (h : AtGrowth (origin := origin) a m slots row s) (e : Loaded l a) (code : GrowthImage a)
    (flag : (underusedSlot .linuxRV,f) ∈ slots) :
    growthValuesAt (h.context e code) = growthInput a.b m row f := by
  exact growthReads e.geometry h.bank flag (fun x => mappedBytes (mapping a s) x 8)
    (fun x ok => mappedWord ok rfl)

def GrowthMemory (a : Invocation) (s : RAMMachine) (slots : List (Nat × Address)) (t : RAMMachine) (u : Bytes) :=
  ResidentFrame a.footprint s t ∧
    Installed .linuxRV a.b u (bytes a t) slots

theorem AtGrowth.writes (h : AtGrowth (origin := origin) a m slots row s) (e : Loaded l a) (code : GrowthImage a)
    (flag : (underusedSlot .linuxRV,f) ∈ slots) :
    GrowthMemory a s slots ((growthValuesAt (h.context e code)).apply (fun u w => patchWord u (a.physical (growthPtr a.b)) w) s) (growthEffect a.b m row f) := by
  have g := e.geometry
  have hit := g.windowHit
  have fit := subvalid g.state hit
  have init : GrowthMemory a s slots s m := ⟨resident_refl _ _,h.bank.drop.drop⟩
  have store (w : Address) : GrowthMemory a s slots
      ((fun u w => patchWord u (a.physical (growthPtr a.b)) w) s w) (written m (growthPtr a.b) w) := by
    have access : canWrite a.b (growthPtr a.b) 8 :=
      ⟨by decide,g.growthState.1,.inl hit⟩
    refine ⟨patch_frame e s (growthPtr a.b) 8 w access,init.2.update g hit ?_⟩
    exact store_bytes (s := s) (v := growthPtr a.b) (n := 8) e fit access w
  have effect := growthLift (fun u w => patchWord u (a.physical (growthPtr a.b)) w) (GrowthMemory a s slots) (growthValuesAt (h.context e code)) init store
  unfold growthEffect
  rw [← h.values e code flag]
  exact effect

end Quic.OnAck.RISCV64
