import Proofs.QuicTPReadARM64Duplicate
import Proofs.QuicTPReadMark

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint}

/-- The recognized ID has been marked. Its value has yet to be validated.
    The staged words and token still represent the previous pending state. -/
structure MarkedAt (a : Invocation os) (s : Arm64.State) (off : Nat) (cur : Address)
    (wire : Wire) (q : Pending) (key : Nat) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + BitVec.ofNat 64 off
  sp : s.sp = a.b.fp os.profile
  conn : reg s 19 = a.b.connection
  cursor : reg s 21 = cur
  stop : reg s 22 = a.b.stop
  seen : reg s 23 = mask (key :: q.seen)
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  mem : LoopMemory os.profile a.b (bytes a.initial.mem) (bytes s.mem) cur wire q
    (saved a.initial)

def markLog (b : Buffers) : List Event :=
  [⟨b.entry+380,4,[]⟩]

theorem markScope (e : Loaded l a) : Scoped os.profile a.b (markLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 380)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem markID (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 380 cur wire q) (args : Payload a s cur id n)
    (flag : reg s 9 = bit id.val) :
    ∃ t, Route engine os.profile a.b c ((markLog a.b).map Observation.step) s t ∧
      MarkedAt a t 384 cur wire q id.val ∧ Payload a t cur id n := by
  let t := duplicateOp4 s
  have pc : t.pc = a.b.entry + 384 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have seen : reg t 23 = mask (id.val :: q.seen) := by
    change reg s 23 ||| reg s 9 = _
    rw [h.seen,flag,set_mask]
  have path : Path engine os.profile a.b (markLog a.b) s t :=
    duplicateOpStep4 e h.frame h.live h.pc
  exact ⟨t,.block path (markScope e),
    ⟨h.frame,h.live,pc,h.sp,h.conn,h.cursor,h.stop,seen,h.ambient,h.mem⟩,
    args.key,args.len,args.finish⟩

end Quic.TPRead.ARM64
