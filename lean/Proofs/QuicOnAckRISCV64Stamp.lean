import Proofs.QuicOnAckRISCV64Fresh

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

open Quic.StreamFree.Registered (written subinside)
variable {t : Bytes}

theorem saveTime (g : Geometry .linuxRV a.b)
    (bank : Installed .linuxRV a.b u t (localSlots a q k m z))
    (w : Address) :
    Installed .linuxRV a.b u (written t (cell .linuxRV a.b 112) w)
      (localSlots a q k m (z.remember w)) := by
  have base : Installed .linuxRV a.b u t (stageSlots a q k m z.flags) := by
    cases z with
    | mk flags stamp =>
      cases stamp
      · exact bank
      exact bank.drop
  exact base.push g (i := 112) (w := w)
    (by decide) (by decide) (by simp [stageSlots,frozen,saved]) rfl

end Quic.OnAck.RISCV64
