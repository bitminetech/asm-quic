import Proofs.QuicHandshakeCompleteX86Submit
import Proofs.QuicDiscardSpaceHandshake

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

open Quic.DropSpaceRecords (readWord)

theorem request_word (e : Loaded l a) (s : Cpu) (i : Nat) (fit : i+8 ≤ 16) :
    readWord (discardRequest a s) i = (getLocal (buffers a) s.mem i).toNat := by
  let p := buffers a
  have pos : localWord p i = p.frameBase os.profile + BitVec.ofNat 64 (localStart os.profile + i) := by
    rw [show localStart os.profile = 0 from by cases os <;> rfl,Nat.zero_add,frame_base];rfl
  have room : localStart os.profile + i + 8 ≤ ownSize os.profile := by
    cases os <;> change 0 + i + 8 ≤ 56 <;> omega
  have nat : (localWord p i).toNat = (p.arg os.profile).toNat + i := by
    rw [pos,e.geometry.arg_nat,Nat.add_assoc]
    exact offset_nat e.geometry.frame_valid room (by decide : 0 < 8)
  have valid : (localWord p i).toNat + 8 ≤ 2^64 := by
    rw [pos]
    exact Nat.le_trans (inside_offset e.geometry.frame_valid room (by decide : 0 < 8)).2 e.geometry.frame_valid
  have eq : readWord (discardRequest a s) i = HeapAlloc.readLE (bytes s.mem) (localWord p i).toNat 8 := by
    rw [nat]
    apply StreamDropRx.readLE_agree
    intro j _
    simp only [discardRequest,Nat.add_assoc,p]
  rw [eq]
  exact Quic.HeapFree.X86_64.le64 s.mem _ valid

theorem Submitted.exactRequest (h : Submitted a s) (e : Loaded l a) :
    DiscardSpace.Same 16 (discardRequest a s) (Confirm.handshake (index a)) := by
  apply DiscardSpace.Registered.handshake_bytes
  · rw [request_word e _ 0 (by decide),h.firstWord]
    exact conn_nat _ _
  · rw [request_word e _ 8 (by decide),h.secondWord];rfl

end Quic.HandshakeComplete.Machine.X86_64
