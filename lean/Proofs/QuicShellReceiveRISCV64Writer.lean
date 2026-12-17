import Proofs.QuicShellReceiveRISCV64Prepare
import Proofs.QuicShellReceiveImage

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false

open Quic.ShellSockaddr (nativeFamily nativeLength)

def writer : Writer RAMMachine where
  get := fun t i => t.mem[i]?
  put := patchRAM
  frame := RetainsRAM
  refl := RetainsRAM.refl
  extend := fun _ t a b h => h.trans (RetainsRAM.patchByte t a b)
  hit := patchRAM_at
  outside := patchRAM_outside

theorem physicalLocations (e : Loaded c l p s) (room : off+2112 ≤ p.extent) :
    Locations .linuxRV p off c.physical := by
  have source (i : Nat) (hi : i < 32) :
      c.physical (plus (buffers .linuxRV p off).input i) = plus c.stack (112+ i) := by
    have eq : plus (buffers .linuxRV p off).input i =
        plus (p.frame .receive .linuxRV) (112+ i) := plus_add _ _ _
    rw [eq,e.native.stackMap _ (by omega)]
  have data (i : Nat) (hi : i < 2048) :
      c.physical (plus (plus p.list off+64) i) = plus (c.physical p.list) (off+64+ i) := by
    have eq : plus p.list off+64 = plus p.list (off+64) := plus_add _ _ _
    rw [eq,show plus (plus p.list (off+64)) i = plus p.list (off+64+ i) from plus_add _ _ _,
      e.native.linear _ (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj eq
    rw [source i hi,source j hj] at eq
    exact Nat.add_left_cancel (plusInj _ (by omega) (by omega) eq)
  · intro i hi j hj eq
    have lim := e.geometry.endPtr
    rw [data i hi,data j hj] at eq
    exact Nat.add_left_cancel (plusInj _ (by omega) (by omega) eq)
  · intro i hi j hj eq
    rw [source i hi,data j hj] at eq
    have hit := eventByte e (i := off+64+j) (by omega)
    rw [e.native.linear _ (by omega),← eq] at hit
    apply e.native.apart _ hit
    have hx := offset_in e.stackValid
      (inside_offset e.stackValid (d := 0) (w := 160) (by change 0+160 ≤ 160;decide) (by decide))
      (show 112+ i < 160 by omega)
    simpa [Layout.frame,plus] using hx

theorem familyBytes (c : Layout) (s : RAMMachine) (v : Address) (d : Datagram)
    (src : ∀ i < 32, read s (c.physical (plus v i)) = nativeByte .linux d i) :
    (mappedBytes (c.snapshot s) v 2).zeroExtend 64 = BitVec.ofNat 64 (nativeFamily .linux d.family) := by
  have a : read s (c.physical v) = nativeByte .linux d 0 := by simpa [plus] using src 0 (by decide)
  have b : read s (c.physical (v+1#64)) = nativeByte .linux d 1 := src 1 (by decide)
  simp only [mappedBytes,Layout.snapshot,a,b]
  simp [nativeByte]
  cases d.family <;> rfl

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
