import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Limit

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

structure Counted (a : Invocation os) (seq prior : Varint) (i n : Nat) (s : State) : Prop where
  base : Epilogue a (original a) s
  conn : reg s 19 = a.b.state + BitVec.ofNat 64 a.b.conn
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  need : reg s 1 = BitVec.ofNat 64 (n+16)
  cursor : reg s 9 = BitVec.ofNat 64 (i+1)
  seq : reg s 22 = BitVec.ofNat 64 seq.val
  prior : reg s 6 = BitVec.ofNat 64 prior.val
  len : reg s 3 = BitVec.ofNat 64 n

def totalLog (p : Buffers) : List Event :=
  [⟨p.entry + 200, 4, []⟩,
   ⟨p.entry + 204, 4, []⟩,
   ⟨p.entry + 208, 4, []⟩,
   ⟨p.entry + 212, 4, []⟩]

theorem testTotal (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (hi : i < a.input.q.stop) (hn : n < 256)
    (q : Measured a seq prior i n s) (p50 : At a s 200) :
    ∃ t, Runs a (totalLog a.b) s t ∧ Counted a seq prior i n t ∧
      At a t (if a.input.q.stop - (i+1) < n + 16 then 596 else 216) := by
  have c := q.base
  have cap := e.cap
  have avail : (BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 (i+1)).toNat =
      a.input.q.stop - (i+1) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have count : (BitVec.ofNat 64 (n+16)).toNat = n + 16 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let u51 := opcb090027 s
  have r50 := site50 e p50
  have p51 : At a u51 204 := by
    refine ⟨?_,p50.live,p50.frame⟩
    change s.pc + 4 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  let u52 := op91004061 u51
  have r51 := site51 e p51
  have p52 : At a u52 208 := by
    refine ⟨?_,p51.live,p51.frame⟩
    change u51.pc + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  have diff : reg u52 7 = BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 (i+1) := by
    change reg s 1 - reg s 9 = _
    rw [q.stop,q.cursor]
  have needed : reg u52 1 = BitVec.ofNat 64 (n+16) := by
    change reg s 3 + 16 = _
    rw [q.len,BitVec.ofNat_add]; rfl
  let u53 := opeb0100ff u52
  have r52 := site52 e p52
  have p53 : At a u53 212 := by
    refine ⟨?_,p52.live,p52.frame⟩
    change u52.pc + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CC u53.pstate = decide (a.input.q.stop - (i+1) < n + 16) := by
    change (!(compareFlags (reg u52 7) (reg u52 1)).c) = _
    rw [compareCarry,diff,needed,avail,count]
    apply Bool.eq_iff_iff.mpr
    simp
  have r53 := site53 e p53
  have run := r50.append (r51.append (r52.append (r53)))
  let t := {u53 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop - (i+1) < n + 16 then 596 else 216)}
  have eq : op54000c03 u53 = t := by
    unfold op54000c03 t
    rw [bit,p53.pc]
    by_cases b : a.input.q.stop - (i+1) < n + 16 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.packet,q.output,needed,q.cursor,q.seq,q.prior,q.len⟩,rfl,c.live,c.frame⟩
  simpa only [observe,totalLog,List.cons_append,List.nil_append] using run

end Quic.FrameNewCid.ARM64
