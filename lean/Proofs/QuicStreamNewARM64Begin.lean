import Proofs.QuicStreamNewARM64Gen

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

structure Building (a : Invocation os) (i n : Nat) (s : State) (off : Nat) : Prop where
  ok : i < a.input.layout.count
  control : Control a (partialState false a.input.layout (original a) (request a) i n) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  conn : reg s 19 = ptr (buffers a) a.input.layout.base.conn
  slot : reg s 22 = ptr (buffers a) (a.input.layout.base.slot i)

theorem Building.before (k : Building a i n s off) {d w : Nat}
    (lo : d + w ≤ a.input.layout.base.conn + 2192) :
    readLE (partialState false a.input.layout (original a) (request a) i n) d w = readLE (original a) d w :=
  partial_read false (p := buffers a) a.input.input.bounds _ _ _ _ lo

theorem start_fields (e : Loaded load a) (ok : i < a.input.layout.count) (k : Located a s i) :
    ∃ t, Runs a (connEvents (buffers a)) s t ∧ Building a i 0 t 116 ∧
      reg t 21 = (buffers a).offset ∧
      t.mem.read64 (outputCell (buffers a)) = BitVec.ofNat 64 a.input.layout.owner := by
  obtain ⟨t,r,c,pc,result,conn,req,slot⟩ :=
    lookup_conn e k.control k.pc k.offset k.conn k.req k.slot (ready_conn (p := buffers a) a.input i)
  exact ⟨t,r,⟨ok,c,pc,conn,slot⟩,req,result⟩

end Quic.StreamNew.ARM64
