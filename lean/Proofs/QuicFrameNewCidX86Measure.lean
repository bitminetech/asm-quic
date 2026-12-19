import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Order

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)

structure Measured (a : Invocation os) (seq prior : Varint) (i n : Nat) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  conn : s.regs.rbx = a.b.state + BitVec.ofNat 64 a.b.conn
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  stop : s.regs.rsi = BitVec.ofNat 64 a.input.q.stop
  cursor : s.regs.r10 = BitVec.ofNat 64 (i+1)
  seq : s.regs.r13 = BitVec.ofNat 64 seq.val
  prior : s.regs.r9 = BitVec.ofNat 64 prior.val
  len : s.regs.rcx = BitVec.ofNat 64 n

def measureLog (p : Buffers) (i : Nat) : List Event :=
  [⟨p.entry + 172, 6, [(.read, relativeAddress p.packet i, 1)]⟩,
   ⟨p.entry + 178, 3, []⟩]

theorem measure (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (hi : i < a.input.q.stop) (q : Positioned a seq prior i s) (p48 : At a s 172) :
    ∃ t, Runs a (measureLog a.b i) s t ∧
      Measured a seq prior i (lengthAt (cpuRead (original a)) a.b.packet i) t ∧
      At a t 181 := by
  have c := q.base
  have val := read_octet e hi c
  have len : (octet a i).zeroExtend 64 =
      BitVec.ofNat 64 (lengthAt (cpuRead (original a)) a.b.packet i) := by
    apply BitVec.eq_of_toNat_eq
    simp [lengthAt,octet,BitVec.zeroExtend]
  let u49 := op420fb64c1500 s
  have r48 := site48 e p48
  have p49 : At a u49 178 := by
    refine ⟨?_,p48.live,p48.frame⟩
    change s.rip + 6 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  let u50 := op49ffc2 u49
  have r49 := site49 e p49
  have p50 : At a u50 181 := by
    refine ⟨?_,p49.live,p49.frame⟩
    change u49.rip + 3 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have run := r48.append (r49)
  refine ⟨u50,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.packet,q.output,q.stop,?_,q.seq,q.prior,?_⟩,p50⟩
  · simpa [observe,measureLog,List.cons_append,List.nil_append,p48.pc,p49.pc,relativeAddress,Ea.addr,Ea.offset,Regs.get,Scale.toVal,q.packet,q.cursor,Size.bytes] using run
  · change s.regs.r10 + 1 = _
    rw [q.cursor,BitVec.ofNat_add]; rfl
  · rw [← len]
    change Value.trunc .b (s.mem.readSize .b (s.regs.rbp + s.regs.r10)) = _
    rw [read_single,q.packet,q.cursor]
    exact congrArg (BitVec.setWidth 64) val

end Quic.FrameNewCid.X86_64
