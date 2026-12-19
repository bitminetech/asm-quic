import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Limit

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

structure Counted (a : Invocation os) (seq prior : Varint) (i n : Nat) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  conn : s.regs.rbx = a.b.state + BitVec.ofNat 64 a.b.conn
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  need : s.regs.rsi = BitVec.ofNat 64 (n+16)
  cursor : s.regs.r10 = BitVec.ofNat 64 (i+1)
  seq : s.regs.r13 = BitVec.ofNat 64 seq.val
  prior : s.regs.r9 = BitVec.ofNat 64 prior.val
  len : s.regs.rcx = BitVec.ofNat 64 n

def totalLog (p : Buffers) : List Event :=
  [⟨p.entry + 206, 3, []⟩,
   ⟨p.entry + 209, 3, []⟩,
   ⟨p.entry + 212, 4, []⟩,
   ⟨p.entry + 216, 3, []⟩,
   ⟨p.entry + 219, 6, []⟩]

theorem testTotal (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (hi : i < a.input.q.stop) (hn : n < 256)
    (q : Measured a seq prior i n s) (p55 : At a s 206) :
    ∃ t, Runs a (totalLog a.b) s t ∧ Counted a seq prior i n t ∧
      At a t (if a.input.q.stop - (i+1) < n + 16 then 683 else 225) := by
  have c := q.base
  have cap := e.cap
  have avail : (BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 (i+1)).toNat =
      a.input.q.stop - (i+1) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have count : (BitVec.ofNat 64 (n+16)).toNat = n + 16 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let u56 := op4889f0 s
  have r55 := site55 e p55
  have p56 : At a u56 209 := by
    refine ⟨?_,p55.live,p55.frame⟩
    change s.rip + 3 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  let u57 := op4c29d0 u56
  have r56 := site56 e p56
  have p57 : At a u57 212 := by
    refine ⟨?_,p56.live,p56.frame⟩
    change u56.rip + 3 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  let u58 := op488d7110 u57
  have r57 := site57 e p57
  have p58 : At a u58 216 := by
    refine ⟨?_,p57.live,p57.frame⟩
    change u57.rip + 4 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  have diff : u58.regs.rax = BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 (i+1) := by
    change s.regs.rsi - s.regs.r10 = _
    rw [q.stop,q.cursor]
  have needed : u58.regs.rsi = BitVec.ofNat 64 (n+16) := by
    change s.regs.rcx + 16 = _
    rw [q.len,BitVec.ofNat_add]; rfl
  let u59 := op4839f0 u58
  have r58 := site58 e p58
  have p59 : At a u59 219 := by
    refine ⟨?_,p58.live,p58.frame⟩
    change u58.rip + 3 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.b.eval u59.flags = decide (a.input.q.stop - (i+1) < n + 16) := by
    change (Flags.sub .q u58.regs.rax u58.regs.rsi u58.flags).cf = _
    rw [carry,diff,needed,avail,count]
  have r59 := site59 e p59
  have run := r55.append (r56.append (r57.append (r58.append (r59))))
  let t := {u59 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop - (i+1) < n + 16 then 683 else 225)}
  have eq : op0f82ca010000 u59 = t := by
    unfold op0f82ca010000 t
    rw [bit,p59.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 219 + 6+458 =
        a.b.entry + BitVec.ofNat 64 683 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 683) (by decide),if_true]
    by_cases b : a.input.q.stop - (i+1) < n + 16 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.packet,q.output,needed,q.cursor,q.seq,q.prior,q.len⟩,rfl,c.live,c.frame⟩
  simpa only [observe,totalLog,List.cons_append,List.nil_append,p55.pc,p56.pc,p57.pc,p58.pc,p59.pc] using run

end Quic.FrameNewCid.X86_64
