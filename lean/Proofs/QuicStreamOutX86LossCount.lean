import Proofs.QuicStreamOutHeadLoss
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86LostSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def lossCountLog (b : Buffers) : List Event :=
  [⟨b.entry+907,7,[(.read,b.stream+128,1)]⟩,
   ⟨b.entry+914,2,[]⟩]

theorem lossCountScope (e : Loaded l a) : Scoped os.profile a.b (lossCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 907)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+128,1)) (show reads os.profile a.b (a.b.stream+128) 1 from
        .inl (subinside g.streamRange (inside_offset g.slot (d := 128) (by change 128+1 ≤ 352;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 914)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem lossCount (e : Loaded l a) (h : Active a s 907 n) {flags : Address}
    (data : s.mem.readSize .q (a.b.stream+128) = flags) :
    ∃ t, Path engine os.profile a.b (lossCountLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 255 = 0 then 1011 else 916) n := by
  have p0 : s.rip = a.b.entry + 907 := h.pc
  have value : s.mem.readSize .b (s.regs.rbp+128) = (flags.setWidth 8).setWidth 64 := by
    rw [h.stream,← data]
    have low : (s.mem.readSize .q (a.b.stream+128)).setWidth 8 = s.mem.read (a.b.stream+128) := by
      change (s.mem.readN (a.b.stream+128) 8).setWidth 8 = _
      rw [Mem.readN]
      simp
    rw [low]
    simp [Mem.readSize,Mem.readN,Size.bytes]
  let u1 := inst907 s
  have r0 := at_inst907 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbp+128,1)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry + 914 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst914 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst914 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (lossCountLog a.b) s (inst914 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 255 = 0) := by
    change Cc.e.eval (Flags.logic .b (s.mem.readSize .b (s.regs.rbp+128) &&& 255) s.undefBit.1 s.flags) = _
    rw [value]
    have cut : flags &&& 255 = (flags.setWidth 8).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and,BitVec.toNat_setWidth]
      change flags.toNat &&& (2^8-1) = flags.toNat % 2^8 % 2^64
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : flags.toNat % 2^8 < 2^64)]
    rw [← cut]
    apply Bool.eq_iff_iff.mpr
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]
  rw [inst914,branch] at path
  by_cases chosen : flags &&& 255 = 0
  · have target : u1.rip+2+95 = a.b.entry+1011 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1011) = true :=
      (e.executable _ (e.geometry.site (d := 1011) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+916 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

theorem testLoss (e : Loaded l a) (src : DataAt a s 907 q) :
    ∃ t, Path engine os.profile a.b (lossCountLog a.b) s t ∧
      DataAt a t (if q.losses.count = 0 then 1011 else 916) q := by
  obtain ⟨t,path,mem,next⟩ := lossCount e src.1 rfl
  have zero := maskedCount (src.words e).losses.count
  simp only [zero] at next
  exact ⟨t,path,src.step next mem⟩

end Quic.StreamOut.X86_64
