import Proofs.QuicAckFrameClaim
import Expected.QuicAckFrameRISCV64Machine
import Proofs.QuicVputRISCV64Baseline
import Proofs.QuicAckFrameRISCV64Prices

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)

theorem childProofs : contracts := Vput.RISCV64.linux_equal

theorem sameHistory {b d : Buffers} {x y : Input} (hx : Valid x) (hy : Valid y)
    (hb : b = d) (hj : x = y) : history b hx = history d hy := by
  subst d y
  rfl

theorem finished {g : Guest} (e : Admitted l g)
    (h : registered.returned g t) :
    Completed g.call g.env g.job e.2.valid t := by
  obtain ⟨u,c⟩ := executeFrame e.1 g.env e.2
  have eq := (c.returned e.1).2 t h
  exact eq ▸ c

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ (childProofs)
  · intro l g e
    have e : Admitted l g := e
    obtain ⟨t,c⟩ := executeFrame e.1 g.env e.2
    exact ⟨t,c.returned e.1⟩
  · intro l g t e run
    have e : Admitted l g := e
    have c := finished e run
    exact ⟨e.1.geometry,e.2,_,c.walk,bounded g.call.b e.2.valid⟩
  · intro l g t e run
    have c := finished e run
    obtain ⟨_,done⟩ := c.saved
    exact ⟨done.exactStatus,c.reported,done.abi,done.frame.2⟩
  · intro l g t k h u e run f run' visible
    have e : Admitted l g := e
    have f : Admitted k h := f
    have c := finished e run
    have d := finished f run'
    exact ⟨_,_,c.walk,d.walk,
      sameHistory e.2.valid f.2.valid visible.1 visible.2⟩

theorem linux_equal : LinuxExpected := baseline

end Quic.AckFrame.RISCV64
