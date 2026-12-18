import Proofs.QuicDerTimeX86Year

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def zoneAddr (b : Buffers) (x : Input) := b.cursor + BitVec.ofNat 64 (x.content.length-1)

theorem zone_eq (b : Buffers) (x : Input) (h : 0 < x.content.length) :
    b.cursor + BitVec.ofNat 64 x.content.length + (-1) = zoneAddr b x := by
  unfold zoneAddr
  have e : x.content.length = x.content.length - 1 + 1 := by omega
  conv => lhs; rw [e,BitVec.ofNat_add]
  bv_omega

theorem last_test (z : BitVec 8) : (some (UInt8.ofBitVec z) ≠ some 90) ↔ z ≠ 90#8 := by
  rw [ne_eq,ne_eq,Option.some.injEq]
  exact not_congr ⟨fun h => congrArg UInt8.toBitVec h,fun h => congrArg UInt8.ofBitVec h⟩

theorem zoneTest (m : Mem) (v : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .b (m.readSize .b v) 90 f) = decide (m.read v ≠ 90#8) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,Mem.readSize,Mem.readN]
  rw [BitVec.and_assoc,BitVec.and_self,show 255#64 = (BitVec.allOnes 8).setWidth 64 by decide,
    BitVec.and_setWidth_allOnes 56 8]
  have lo (x : BitVec 8) : (0#56 ++ x) = 0#64 ↔ x = 0#8 := by
    constructor
    · intro h
      have a := congrArg BitVec.toNat h
      change (0#56 ++ x).toNat = 0 at a
      rw [BitVec.toNat_append] at a
      simp at a
      exact BitVec.eq_of_toNat_eq a
    · rintro rfl; rfl
  simp only [lo]
  bv_omega

structure CheckedZone (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  active : Live a s off
  pos : s.regs.rbx = a.b.cursor
  tag : s.regs.r13 = BitVec.ofNat 64 a.input.tag.toNat
  width : s.regs.rbp = BitVec.ofNat 64 n

def zoneLog (b : Buffers) (x : Input) : List Event :=
  [⟨b.entry + 85,5,[(.read,zoneAddr b x,1)]⟩,
   ⟨b.entry + 90,6,[]⟩]

theorem checkZone {n : Nat} (e : Loaded load a) (pos : 0 < a.input.content.length)
    (c : SizedYear a s n) :
    ∃ t, Runs a (zoneLog a.b a.input) s t ∧
      CheckedZone a t n (if a.input.content.getLast? ≠ some 90 then 523 else 96) := by
  have h := c.testing
  have live := h.active
  have last := e.source.lastByte e.geometry live.bank.view pos
  have fit := e.source.lastInside e.geometry pos
  let addr := zoneAddr a.b a.input
  change a.input.content.getLast? = some ((bytes s.mem) addr.toNat) at last
  rw [byteAt] at last
  have p := live.atPC
  let u25 := op807c13ff5a s
  have r24 := site24 e p
  have p25 : At a u25 90 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have v : s.regs.rbx + s.regs.rdx + (-1) = addr := by
    rw [h.pos,h.len];exact zone_eq _ _ pos
  have q := site25 e p25
  have cond : Cc.ne.eval u25.flags = decide (a.input.content.getLast? ≠ some 90) := by
    unfold u25 op807c13ff5a
    dsimp only
    rw [v,zoneTest,last]
    exact decide_eq_decide.mpr (last_test _).symm
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.content.getLast? ≠ some 90 then 523 else 96)
  let z := {u25 with rip := dest}
  have jump : op0f85ab010000 u25 = z := by
    unfold op0f85ab010000 z dest
    rw [cond,p25.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 90#64 + 6 + 427 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r24.append q
  simp only [observe,p.pc,p25.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,Regs.get,
    Size.bytes,Bool.false_eq_true,if_false] at path
  refine ⟨z,?_,⟨⟨rfl,p25.live,p25.frame⟩,live.stack,live.bank,live.ambient⟩,h.pos,h.tag,c.width⟩
  unfold zoneLog
  rw [← show _ = zoneAddr a.b a.input from v]
  simp only [show s.regs.rdx * Scale.s1.toVal = s.regs.rdx from BitVec.mul_one _] at path
  exact path

end Quic.DerTime.X86_64
