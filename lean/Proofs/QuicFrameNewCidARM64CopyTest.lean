import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64ByteStep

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

variable {h : Prefix} {d : Controls} {id src dst n i : Nat} {m : Bytes}

def idTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 512, 4, []⟩,
   ⟨p.entry + 516, 4, []⟩,
   ⟨p.entry + 520, 4, []⟩]

theorem idTest (e : Loaded load a) (small : n ≤ 20) (lt : i < n)
    (q : Moving a h d id m src dst n i s) (p128 : At a s 512) :
    ∃ t, Runs a (idTestLog a.b) s t ∧ Moving a h d id m src dst n (i+1) t ∧
      At a t (if i+1 < n then 504 else 524) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (i+1)).toNat = i+1 := nat64 (by omega)
  have right : (BitVec.ofNat 64 n).toNat = n := nat64 (by omega)
  let u129 := op91000529 s
  have r128 := site128 e p128
  have p129 : At a u129 516 := by
    refine ⟨?_,p128.live,p128.frame⟩
    change s.pc + 4 = _
    rw [p128.pc,BitVec.add_assoc]
    rfl
  have pos : reg u129 9 = BitVec.ofNat 64 (i+1) := by
    change reg s 9 + 1 = _
    rw [q.cursor,BitVec.ofNat_add]; rfl
  have count : reg u129 3 = BitVec.ofNat 64 n := q.len
  let u130 := opeb03013f u129
  have r129 := site129 e p129
  have p130 : At a u130 520 := by
    refine ⟨?_,p129.live,p129.frame⟩
    change u129.pc + 4 = _
    rw [p129.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CC u130.pstate = decide (i+1 < n) := by
    change (!(compareFlags (reg u129 9) (reg u129 3)).c) = _
    rw [compareCarry,pos,count,left,right]
    apply Bool.eq_iff_iff.mpr
    simp
  have r130 := site130 e p130
  have run := r128.append (r129.append (r130))
  let t := {u130 with pc := (buffers a).entry + BitVec.ofNat 64 (if i+1 < n then 504 else 524)}
  have eq : op54ffff83 u130 = t := by
    unfold op54ffff83 t
    rw [bit,p130.pc]
    by_cases b : i+1 < n <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.output,q.next,q.prior,q.queued,q.src,q.dst,q.len,pos⟩,rfl,c.live,c.frame⟩
  simpa only [observe,idTestLog,List.cons_append,List.nil_append] using run

def tokenTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 548, 4, []⟩,
   ⟨p.entry + 552, 4, []⟩,
   ⟨p.entry + 556, 4, []⟩]

theorem tokenTest (e : Loaded load a) (small : n ≤ 20) (lt : i < n)
    (q : Moving a h d id m src dst n i s) (p137 : At a s 548) :
    ∃ t, Runs a (tokenTestLog a.b) s t ∧ Moving a h d id m src dst n (i+1) t ∧
      At a t (if i+1 < n then 540 else 560) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (i+1)).toNat = i+1 := nat64 (by omega)
  have right : (BitVec.ofNat 64 n).toNat = n := nat64 (by omega)
  let u138 := op91000529 s
  have r137 := site137 e p137
  have p138 : At a u138 552 := by
    refine ⟨?_,p137.live,p137.frame⟩
    change s.pc + 4 = _
    rw [p137.pc,BitVec.add_assoc]
    rfl
  have pos : reg u138 9 = BitVec.ofNat 64 (i+1) := by
    change reg s 9 + 1 = _
    rw [q.cursor,BitVec.ofNat_add]; rfl
  have count : reg u138 3 = BitVec.ofNat 64 n := q.len
  let u139 := opeb03013f u138
  have r138 := site138 e p138
  have p139 : At a u139 556 := by
    refine ⟨?_,p138.live,p138.frame⟩
    change u138.pc + 4 = _
    rw [p138.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CC u139.pstate = decide (i+1 < n) := by
    change (!(compareFlags (reg u138 9) (reg u138 3)).c) = _
    rw [compareCarry,pos,count,left,right]
    apply Bool.eq_iff_iff.mpr
    simp
  have r139 := site139 e p139
  have run := r137.append (r138.append (r139))
  let t := {u139 with pc := (buffers a).entry + BitVec.ofNat 64 (if i+1 < n then 540 else 560)}
  have eq : op54ffff83 u139 = t := by
    unfold op54ffff83 t
    rw [bit,p139.pc]
    by_cases b : i+1 < n <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.output,q.next,q.prior,q.queued,q.src,q.dst,q.len,pos⟩,rfl,c.live,c.frame⟩
  simpa only [observe,tokenTestLog,List.cons_append,List.nil_append] using run

end Quic.FrameNewCid.ARM64
