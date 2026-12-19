import Proofs.QuicDerTimeARM64Compare
import Proofs.QuicFrameStreamARM64Header

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)
open Quic.DerTime.ARM64 (unsignedHi)

structure Measured (a : Invocation os) (id off len : Varint) (i : Nat) (s : State) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (prefixWords a.input.q id off len)
  state : reg s 19 = a.b.state
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  kind : reg s 22 = BitVec.ofNat 64 a.input.q.kind
  cursor : reg s 9 = BitVec.ofNat 64 i
  length : reg s 11 = BitVec.ofNat 64 len.val
  remain : reg s 8 = BitVec.ofNat 64 (a.input.q.stop - i)

def measureLog (p : Buffers) : List Event :=
  [⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, [(.read, frameBase p + 88, 8)]⟩,
   ⟨p.entry + 168, 4, []⟩,
   ⟨p.entry + 172, 4, []⟩]

theorem measure (e : Loaded load a) {id off len : Varint} {i : Nat}
    (d : Parsed a s id off len i) :
    ∃ t, Runs a (measureLog (buffers a)) s t ∧ Measured a id off len i t ∧
      At a t (if a.input.q.stop - i < len.val then 236 else 176) := by
  have p40 := d.pc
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
  have pos : frameBase (buffers a) + 88 = a.b.args os.profile + BitVec.ofNat 64 24 := by
    rw [args_eq,BitVec.add_assoc];rfl
  have val : wordAt (bytes s.mem) (frameBase (buffers a) + 88) = BitVec.ofNat 64 len.val := by
    rw [pos]
    exact h.words 3 (by simp [prefixWords])
  let u41 := opcb090028 s
  have r40 := site40 e p40
  have p41 : At a u41 164 := by
    refine ⟨?_,p40.live,p40.frame⟩
    change s.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  let u42 := opf9402feb u41
  have r41 := site41 e p41 (aligned_sp e c.sp) (by change s.mem.canRead (s.sp+88) 8 = true; rw [c.sp,pos]; exact c.frame.read e _ _ (.inr (.inr (.inl cell.read))))
  have p42 : At a u42 168 := by
    refine ⟨?_,p41.live,p41.frame⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  let u43 := opeb08017f u42
  have r42 := site42 e p42
  have p43 : At a u43 172 := by
    refine ⟨?_,p42.live,p42.frame⟩
    change u42.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have pre := r40.append (r41.append (r42))
  have run := pre.append (site43 e p43)
  have count : reg u43 11 = BitVec.ofNat 64 len.val := by
    change s.mem.read64 (s.sp+88) = _
    rw [c.sp,read_word _ _ (by rw [pos]; exact cell.fit),val]
  have rest : reg u43 8 = BitVec.ofNat 64 (a.input.q.stop - i) := by
    change reg s 1 - reg s 9 = _
    rw [h.stop,d.state.cursor,remaining]
  have bit : ConditionHolds .HI u43.pstate = decide (a.input.q.stop - i < len.val) := by
    change ConditionHolds .HI (AddWithCarry64 (reg u43 11) (~~~(reg u43 8)) true).2 = _
    rw [unsignedHi,count,rest,diff,vl]
  let t := {u43 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop - i < len.val then 236 else 176)}
  have eq : op54000208 u43 = t := by
    unfold op54000208 t
    rw [bit,p43.pc]
    by_cases b : a.input.q.stop - i < len.val <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,
    h.state,h.packet,h.output,h.kind,d.state.cursor,count,rest⟩,rfl,c.live,c.frame⟩
  have stack : u41.sp = frameBase (buffers a) := c.sp
  simpa [observe,measureLog,stack] using run

end Quic.FrameStream.ARM64
