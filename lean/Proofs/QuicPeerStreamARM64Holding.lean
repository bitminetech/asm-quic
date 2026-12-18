import Proofs.QuicPeerStreamARM64Push
import Proofs.QuicPeerStreamRequest

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Control (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  sp : s.sp = frameBase (buffers a)
  state : reg s 24 = a.b.state
  output : reg s 23 = a.b.output
  conn : reg s 19 = a.b.state + BitVec.ofNat 64 a.input.layout.base.conn
  owner : wordAt (bytes s.mem) ((buffers a).localBase os.profile) = BitVec.ofNat 64 a.input.layout.base.conn

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

theorem local_address (a : Invocation os) :
    frameBase (buffers a) + 96 = (buffers a).localBase os.profile := by
  cases os <;> rfl

theorem protect_saved (e : Loaded load a) (spill : Spill (saveBase (buffers a)) (saved a) m)
    (w : Address) : Spill (saveBase (buffers a)) (saved a) (written m ((buffers a).localBase os.profile) w) := by
  apply spill.keep
  intro i hi
  apply wordPreserved
  have pos := e.geometry.locals.2.1
  change i < 12 at hi
  have eq : Registered.frame os.profile = 128 := by cases os <;> rfl
  have ofs : localAt os.profile = 96 := by cases os <;> rfl
  have addr := (e.geometry.slot (n := 8) (save_position a i) (by rw [eq]; omega)
    (by decide) (by omega)).2.1
  rw [addr,pos,ofs]
  omega

end Quic.PeerStream.ARM64
