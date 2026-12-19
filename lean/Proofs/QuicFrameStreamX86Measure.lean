import Proofs.QuicDerTimeX86Compare
import Proofs.QuicFrameStreamX86Header

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)
open Quic.DerTime.X86_64 (unsignedHi)

structure Measured (a : Invocation os) (id off len : Varint) (i : Nat) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (prefixWords a.input.q id off len)
  state : s.regs.rbx = a.b.state
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  kind : s.regs.r13 = BitVec.ofNat 64 a.input.q.kind
  cursor : s.regs.r10 = BitVec.ofNat 64 i
  length : s.regs.rax = BitVec.ofNat 64 len.val
  remain : s.regs.rsi = BitVec.ofNat 64 (a.input.q.stop - i)

def measureLog (p : Buffers) : List Event :=
  [⟨p.entry + 153, 3, []⟩,
   ⟨p.entry + 156, 5, [(.read, frameBase p + 56, 8)]⟩,
   ⟨p.entry + 161, 3, []⟩,
   ⟨p.entry + 164, 2, []⟩]

theorem measure (e : Loaded load a) {id off len : Varint} {i : Nat}
    (d : Parsed a s id off len i) :
    ∃ t, Runs a (measureLog (buffers a)) s t ∧ Measured a id off len i t ∧
      At a t (if a.input.q.stop - i < len.val then 242 else 166) := by
  have p45 := d.pc
  have h := d.state.fixed
  have c := h.base
  have hi := d.cursor
  have cap := a.input.cap
  have size := len.isLt
  have remaining : BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 i =
      BitVec.ofNat 64 (a.input.q.stop - i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have diff : (BitVec.ofNat 64 (a.input.q.stop - i)).toNat = a.input.q.stop - i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have vl : (BitVec.ofNat 64 len.val).toNat = len.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have cell := e.geometry.args_fit 24 (by decide) (by decide)
  have pos : frameBase (buffers a) + 56 = a.b.args os.profile + BitVec.ofNat 64 24 := by
    rw [args_eq,BitVec.add_assoc];rfl
  have val : wordAt (bytes s.mem) (frameBase (buffers a) + 56) = BitVec.ofNat 64 len.val := by
    rw [pos]
    exact h.words 3 (by simp [prefixWords])
  let u46 := op4c29d6 s
  have r45 := site45 e p45
  have p46 : At a u46 156 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change s.rip + 3 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := op488b442438 u46
  have r46 := site46 e p46
  have p47 : At a u47 161 := by
    refine ⟨?_,p46.live,p46.frame⟩
    change u46.rip + 5 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  let u48 := op4839f0 u47
  have r47 := site47 e p47
  have p48 : At a u48 164 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change u47.rip + 3 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have pre := r45.append (r46.append (r47))
  have run := pre.append (site48 e p48)
  have count : u48.regs.rax = BitVec.ofNat 64 len.val := by
    change s.mem.readSize .q (s.regs.rsp+56) = _
    rw [c.sp,read_word _ _ (by rw [pos]; exact cell.fit),val]
  have rest : u48.regs.rsi = BitVec.ofNat 64 (a.input.q.stop - i) := by
    change s.regs.rsi - s.regs.r10 = _
    rw [h.stop,d.state.cursor,remaining]
  have bit : Cc.a.eval u48.flags = decide (a.input.q.stop - i < len.val) := by
    change Cc.a.eval (Flags.sub .q u48.regs.rax u48.regs.rsi u47.flags) = _
    rw [unsignedHi,count,rest,diff,vl]
  rw [show op4839f0 u47 = u48 from rfl] at run
  let t := {u48 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop - i < len.val then 242 else 166)}
  have eq : op774c u48 = t := by
    unfold op774c t
    rw [bit,p48.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 164 + 2+76 =
        a.b.entry + BitVec.ofNat 64 242 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 242) (by decide),if_true]
    by_cases b : a.input.q.stop - i < len.val <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,
    h.state,h.packet,h.output,h.kind,d.state.cursor,count,rest⟩,rfl,c.live,c.frame⟩
  have stack : u46.regs.rsp = frameBase (buffers a) := c.sp
  simpa [observe,measureLog,stack,p45.pc,p46.pc,p47.pc,p48.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] using run

end Quic.FrameStream.X86_64
