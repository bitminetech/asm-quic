import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Order

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

structure Measured (a : Invocation os) (seq prior : Varint) (i n : Nat) (s : State) : Prop where
  base : Epilogue a (original a) s
  conn : reg s 19 = a.b.state + BitVec.ofNat 64 a.b.conn
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  stop : reg s 1 = BitVec.ofNat 64 a.input.q.stop
  cursor : reg s 9 = BitVec.ofNat 64 (i+1)
  seq : reg s 22 = BitVec.ofNat 64 seq.val
  prior : reg s 6 = BitVec.ofNat 64 prior.val
  len : reg s 3 = BitVec.ofNat 64 n

def measureLog (p : Buffers) (i : Nat) : List Event :=
  [⟨p.entry + 176, 4, [(.read, relativeAddress p.packet i, 1)]⟩,
   ⟨p.entry + 180, 4, []⟩]

theorem measure (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (hi : i < a.input.q.stop) (q : Positioned a seq prior i s) (p44 : At a s 176) :
    ∃ t, Runs a (measureLog a.b i) s t ∧
      Measured a seq prior i (lengthAt (cpuRead (original a)) a.b.packet i) t ∧
      At a t 184 := by
  have c := q.base
  have val := read_octet e hi c
  have len : (octet a i).zeroExtend 64 =
      BitVec.ofNat 64 (lengthAt (cpuRead (original a)) a.b.packet i) := by
    apply BitVec.eq_of_toNat_eq
    simp [lengthAt,octet,BitVec.zeroExtend]
  have permit : s.mem.canRead (reg s 20 + reg s 9) 1 = true := by
    rw [q.packet,q.cursor]
    exact c.frame.packet e _ (octet_scope e hi)
  let u45 := op38696a83 s
  have r44 := site44 e p44 permit
  have p45 : At a u45 180 := by
    refine ⟨?_,p44.live,p44.frame⟩
    change s.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  let u46 := op91000529 u45
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  have run := r44.append (r45)
  refine ⟨u46,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.packet,q.output,q.stop,?_,q.seq,q.prior,?_⟩,p46⟩
  · simpa only [observe,measureLog,List.cons_append,List.nil_append,q.packet,q.cursor] using run
  · change reg s 9 + 1 = _
    rw [q.cursor,BitVec.ofNat_add]; rfl
  · rw [← len]
    change (s.mem.read8 (reg s 20 + reg s 9)).setWidth 64 = _
    rw [q.packet,q.cursor]
    exact congrArg (BitVec.setWidth 64) val

end Quic.FrameNewCid.ARM64
