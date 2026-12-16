import Proofs.QuicHandshakeCompleteRISCV64Submit
import Proofs.QuicDiscardSpaceHandshake

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

open Quic.DropSpaceRecords (readWord)

theorem request_word (e : Loaded l a) (s : RAMMachine) (i : Nat) (fit : i+8 ≤ 16) :
    readWord (discardRequest a s) i = (getLocal (buffers a) (bytes a s) i).toNat := by
  let p := buffers a
  have pos : localWord p i = p.frameBase .linuxRV + BitVec.ofNat 64 (localStart .linuxRV + i) := by
    rfl
  have room : localStart .linuxRV + i + 8 ≤ ownSize .linuxRV := by
    change 112 + i + 8 ≤ 128 <;> omega
  have nat : (localWord p i).toNat = (p.arg .linuxRV).toNat + i := by
    rw [pos,e.geometry.arg_nat,Nat.add_assoc]
    exact offset_nat e.geometry.frame_valid room (by decide : 0 < 8)
  have valid : (localWord p i).toNat + 8 ≤ 2^64 := by
    rw [pos]
    exact Nat.le_trans (inside_offset e.geometry.frame_valid room (by decide : 0 < 8)).2 e.geometry.frame_valid
  have eq : readWord (discardRequest a s) i = HeapAlloc.readLE (bytes a s) (localWord p i).toNat 8 := by
    rw [nat]
    apply StreamDropRx.readLE_agree
    intro j _
    simp only [discardRequest,Nat.add_assoc,p]
  rw [eq]
  exact (StreamAdvance.wordNat (bytes a s) (localWord p i).toNat).symm

theorem Submitted.exactRequest (h : Submitted a s) (e : Loaded l a) :
    DiscardSpace.Same 16 (discardRequest a s) (Confirm.handshake (index a)) := by
  apply DiscardSpace.Registered.handshake_bytes
  · rw [request_word e _ 0 (by decide),h.firstWord]
    exact conn_nat _ _
  · rw [request_word e _ 8 (by decide),h.secondWord];rfl

end Quic.HandshakeComplete.Machine.RISCV64
