import Proofs.QuicTlsAppendARM64Loop
import Proofs.QuicTPWriteCopy
import Proofs.QuicTPWriteARM64Return
import Proofs.QuicTPWriteARM64Step

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
def moveBase (k : Fin 8) : Nat := ([104, 180, 256, 332, 408, 484, 540, 584] : List Nat)[k.val]

theorem fin8 (k : Fin 8) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

theorem byteWrite (m : Memory) (v : Address) (value : BitVec 8) :
    ByteWrite (bytes m) (bytes (m.write8 v value)) v (UInt8.ofBitVec value) := by
  intro q
  have addr (m : Memory) : bytes m q.toNat = UInt8.ofBitVec (m.read8 q) :=
    Quic.StreamAdvance.ARM64.bytes_address m q
  rw [addr,addr]
  by_cases eq : q = v
  · rw [if_pos eq,eq,TlsAppend.ARM64.readWritten]
  · rw [if_neg eq,TlsAppend.ARM64.readUnchanged _ _ _ _ eq]

theorem byteFrame (m : Memory) {v : Address} (ok : a.b.arena.Contains v) (value : BitVec 8) :
    MemoryFrame (Writable os.profile a.b) m (m.write8 v value) :=
  ⟨fun _ h => TlsAppend.ARM64.readUnchanged _ _ _ _ (fun eq => h (.inr (.inl (eq.symm ▸ ok)))),
    fun _ => Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _,
    fun _ _ => TlsAppend.ARM64.readPermPreserved _ _ _ _ _⟩

theorem moveAt0 (e : Loaded l a) (h : At a s (moveBase k + 0)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (moveBase k + 0),4,(observe (buffers a).entry 26 s).data⟩] s (opb40000a2 s) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact site26 e h
  · exact site45 e h
  · exact site64 e h
  · exact site83 e h
  · exact site102 e h
  · exact site121 e h
  · exact site135 e h
  · exact site146 e h

theorem moveAt4 (e : Loaded l a) (h : At a s (moveBase k + 4))
    (h0 : s.mem.canRead (reg s 1) 1 = true) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (moveBase k + 4),4,(observe (buffers a).entry 27 s).data⟩] s (op38401423 s) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact site27 e h h0
  · exact site46 e h h0
  · exact site65 e h h0
  · exact site84 e h h0
  · exact site103 e h h0
  · exact site122 e h h0
  · exact site136 e h h0
  · exact site147 e h h0

theorem moveAt8 (e : Loaded l a) (h : At a s (moveBase k + 8))
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (moveBase k + 8),4,(observe (buffers a).entry 28 s).data⟩] s (op38001403 s) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact site28 e h h0
  · exact site47 e h h0
  · exact site66 e h h0
  · exact site85 e h h0
  · exact site104 e h h0
  · exact site123 e h h0
  · exact site137 e h h0
  · exact site148 e h h0

theorem moveAt12 (e : Loaded l a) (h : At a s (moveBase k + 12)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (moveBase k + 12),4,(observe (buffers a).entry 29 s).data⟩] s (opf1000442 s) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact site29 e h
  · exact site48 e h
  · exact site67 e h
  · exact site86 e h
  · exact site105 e h
  · exact site124 e h
  · exact site138 e h
  · exact site149 e h

theorem moveAt16 (e : Loaded l a) (h : At a s (moveBase k + 16)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (moveBase k + 16),4,(observe (buffers a).entry 30 s).data⟩] s (op54ffffa1 s) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact site30 e h
  · exact site49 e h
  · exact site68 e h
  · exact site87 e h
  · exact site106 e h
  · exact site125 e h
  · exact site139 e h
  · exact site150 e h

end Quic.TPWrite.ARM64
