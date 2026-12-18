import Proofs.QuicPeerStreamX86Push
import Proofs.QuicPeerStreamRequest

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Control (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  sp : s.regs.rsp = frameBase (buffers a)
  state : s.regs.r15 = a.b.state
  output : s.regs.r13 = a.b.output
  conn : s.regs.rbx = a.b.state + BitVec.ofNat 64 a.input.layout.base.conn
  owner : wordAt (bytes s.mem) ((buffers a).localBase os.profile) = BitVec.ofNat 64 a.input.layout.base.conn

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

theorem local_address (a : Invocation os) :
    frameBase (buffers a) + 0 = (buffers a).localBase os.profile := by
  cases os <;> rfl

theorem protect_saved (e : Loaded load a) (spill : Spill (saveBase (buffers a)) (saved a) m)
    (w : Address) : Spill (saveBase (buffers a)) (saved a) (written m ((buffers a).localBase os.profile) w) := by
  apply spill.keep
  intro i hi
  apply wordPreserved
  have pos := e.geometry.locals.2.1
  change i < 6 at hi
  have eq : Registered.frame os.profile = 88 := by cases os <;> rfl
  have ofs : localAt os.profile = 0 := by cases os <;> rfl
  have addr := (e.geometry.slot (n := 8) (save_position a i) (by rw [eq]; omega)
    (by decide) (by omega)).2.1
  rw [addr,pos,ofs]
  omega

end Quic.PeerStream.X86_64
