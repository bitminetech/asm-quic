import Proofs.QuicTPReadARM64CIDArgs
import Proofs.QuicTPReadCIDSpill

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
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

structure CIDArrived (a : Invocation os) (t : Arm64.State) (k : Identity)
    (cur last : Address) (wire v : Wire) (q : Pending) : Prop where
  frame : Framed a t
  live : t.status = .Running
  pc : t.pc = a.b.child .cid
  returning : reg t 30 = cidResume k a.b
  sp : t.sp = a.b.fp os.profile
  conn : reg t 19 = a.b.connection
  cursor : reg t 21 = cur
  stop : reg t 22 = a.b.stop
  seen : reg t 23 = mask q.seen
  ambient : t.vregs = a.initial.vregs ∧ reg t 18 = reg a.initial 18
  mem : LoopMemory os.profile a.b (bytes a.initial.mem) (bytes t.mem) cur wire q
    (saved a.initial)
  ptr : reg t 0 = (a.b.slot os.profile)
  sizePtr : reg t 1 = (cell os.profile a.b (countOffset os.profile))
  record : reg t 2 = (Quic.Equal.address a.b.connection k.offset)
  output : reg t 3 = (cell os.profile a.b (resultOffset os.profile))
  finish : reg t 26 = last
  count : wordAt (bytes t.mem) (cell os.profile a.b (countOffset os.profile)) = BitVec.ofNat 64 v.length
  data : Stores t.mem.read8 (a.b.slot os.profile) v

def cidInvokeLog (k : Identity) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (cidOffset k),4,[]⟩]

theorem arriveCID (e : Loaded l a) (c : Children Arm64.State)
    (args : CIDArgs a s k cur last wire v q) :
    ∃ t, Route engine os.profile a.b c ((cidInvokeLog k a.b).map Observation.step) s t ∧
      CIDArrived a t k cur last wire v q := by
  have h := args.loop
  let u := callCID k s
  have scope : Scoped os.profile a.b (cidInvokeLog k a.b) :=
    .cons (e.geometry.observed (d := cidOffset k) (by rw [size os];cases k <;> decide)
      (by decide) noAccess) .empty
  have call := cidStep k e h.frame h.live h.pc
  refine ⟨u,.block call scope,h.frame,h.live,?_,?_,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,
    h.mem,args.ptr,args.sizePtr,args.record,args.output,args.finish,args.count,args.data⟩
  · change s.pc + cidDistance k = _
    rw [h.pc,cidTarget e]
  · change s.pc + 4 = _
    rw [h.pc,cidResume,BitVec.add_assoc,BitVec.ofNat_add];rfl

end Quic.TPRead.ARM64
