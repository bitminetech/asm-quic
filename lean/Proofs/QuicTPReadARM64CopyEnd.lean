import Proofs.QuicTPReadARM64CopyResult
import Proofs.QuicTPReadPublication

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


structure PublishAt (a : Invocation os) (s : Arm64.State) (off : Nat) (orig : Bytes)
    (q : Pending) (j : Nat) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + BitVec.ofNat 64 off
  sp : s.sp = a.b.fp os.profile
  conn : reg s 19 = a.b.connection
  seen : reg s 23 = mask q.seen
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  base : reg s 11 = a.b.connection + 2040
  mem : Publishing os.profile a.b (bytes a.initial.mem) orig (bytes s.mem) q (saved a.initial) j

def addressLog (b : Buffers) : List Event := [⟨b.entry + 1108,4,[]⟩]

theorem beginPublication (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1108 a.b.stop [] q) :
    ∃ t, Route engine os.profile a.b c ((addressLog a.b).map Observation.step) s t ∧
      PublishAt a t 1112 (bytes s.mem) q 0 := by
  have path : Path engine os.profile a.b (addressLog a.b) s (publishOp0 s) := by
    simpa [observe,addressLog] using publishOpStep0 e h.frame h.live h.pc
  have pc : s.pc + 4 = a.b.entry + 1112 := by rw [h.pc,BitVec.add_assoc];rfl
  exact ⟨_,.block path (Scoped.cons (e.geometry.observed (d := 1108) (by rw [size os];decide)
    (by decide) noAccess) Scoped.empty),h.frame,h.live,pc,h.sp,h.conn,h.seen,h.ambient,
    congrArg (· + 2040) h.conn,.start h.mem e.geometry⟩

def pairLog (p : Profile) (b : Buffers) (j : Nat) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (1112+4*j),4,[(.read,cell p b (160+8*j),16)]⟩,
   ⟨b.entry+BitVec.ofNat 64 (1116+4*j),4,[(.write,fieldAddr b (2040+8*j),16)]⟩]

theorem pairScope (e : Loaded l a) {j : Nat} (fit : j < 8) :
    Scoped os.profile a.b (pairLog os.profile a.b j) := by
  have g := e.geometry
  have top : frame os.profile = 256 := by cases os <;> rfl
  refine .cons (g.observed (d := 1112+4*j) (by rw [size os];omega) (by decide)
    (singleAccess (x := (.read,cell os.profile a.b (160+8*j),16))
      (show reads os.profile a.b _ _ from .inr (.inr (g.frameRead (by omega) (by decide)))))) ?_
  refine .cons (g.observed (d := 1116+4*j) (by rw [size os];omega) (by decide)
    (singleAccess (x := (.write,fieldAddr a.b (2040+8*j),16))
      (show writes os.profile a.b _ _ from .inl ?_))) .empty
  exact Quic.HeapAlloc.Registered.inside_offset g.record (d := 2040+8*j)
    (by change 2040+8*j+16 ≤ 2120;omega) (by decide)

end Quic.TPRead.ARM64
