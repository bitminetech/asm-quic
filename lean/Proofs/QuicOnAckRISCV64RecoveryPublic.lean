import Proofs.QuicOnAckRISCV64Recover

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

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


variable {a' : Invocation} {es fs : Trace} {f g : Address} {u' w' : Bytes}
  {x' : DetectLoss.Expected.Input}

theorem RecoveryShown.equal (eq : a.b = a'.b) (lt : ring.head < ring.capacity)
    (detect : DetectorAgrees .linuxRV a.b ring x x' u u')
    (agree : RecoveryAgrees a.b ring count f g w w')
    (left : RecoveryShown a x ring count f u w es)
    (right : RecoveryShown a' x' ring count g u' w' fs) : es = fs := by
  obtain ⟨d,c,shown,seen,rfl⟩ := left
  obtain ⟨d',c',shown',seen',rfl⟩ := right
  rw [← eq] at shown'
  have first := shown.equal shown' detect
  have same : ∀ j, 0 ≤ j → j < 0+count → growthKey a.b ring f w j = growthKey a'.b ring g w' j := by
    intro j _ bound
    rw [← eq]
    exact agree.growth _ (by omega)
  have second := Grown.equal eq same seen seen'
  have third : tidyTrace a.b ring count (growthPrefix a.b f ring w count) .linuxRV =
      tidyTrace a.b ring count (growthPrefix a.b g ring w' count) .linuxRV := by
    unfold tidyTrace
    dsimp only
    rw [tidyScanEq _ _ _ _ _ _ _ lt agree.live]
  rw [first,second,← eq,third,agree.peer]
  simp only [detectionTrace,detectRoute,cleanupLog,validationLog,checkHandshakeLog,spaceRoute,eq]

theorem rearmEqual (eq : a.b = a'.b) (agree : TimerAgrees a.b u u') {log log' : TimerEvents}
    (left : TimerEventsFor a u log) (right : TimerEventsFor a' u' log') :
    rearmLog a log = rearmLog a' log' := by
  rw [TimerEventsFor.unique left right eq agree]
  unfold rearmLog
  rw [eq]

end Quic.OnAck.RISCV64
