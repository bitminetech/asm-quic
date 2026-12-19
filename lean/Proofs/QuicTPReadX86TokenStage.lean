import Proofs.QuicTPReadX86TokenCopySites
import Proofs.QuicTPReadTokenMask

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def tokenAlignLog (b : Buffers) : List Event :=
  [⟨b.entry+988,8,[]⟩,
   ⟨b.entry+996,3,[]⟩,
   ⟨b.entry+999,5,[]⟩,
   ⟨b.entry+1004,3,[]⟩,
   ⟨b.entry+1007,3,[]⟩,
   ⟨b.entry+1010,3,[]⟩,
   ⟨b.entry+1013,2,[]⟩]

theorem tokenAlignScope (e : Loaded l a) : Scoped os.profile a.b (tokenAlignLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 988)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 996)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 999)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1004)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1007)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1010)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1013)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tokenFlag (x : Address) (f : Flags) (af : Bool) :
    Cc.ne.eval (Flags.logic .b (Value.trunc .b x &&& 7) af f) = decide (x &&& 7 ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,
    BitVec.and_assoc]
  try rfl

theorem tokenAddresses (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 988 cur wire q 2)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c (((tokenAlignLog a.b).take 2).map Observation.step) s t ∧
      MarkedAt a t 999 cur wire q 2 ∧
      t.regs.rdi = tokenBase os.profile a.b ∧ t.regs.rsi = cur ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have p0 : s.rip = a.b.entry + 988 := h.pc
  have f0 := h.frame
  have live0 := h.live
  have r0 := tokenMoveStep0 e f0 live0 p0
  let u1 := tokenMove0 s
  have f1 : Framed a u1 := f0.sameMem rfl
  have live1 : u1.ms = none := live0
  have p1 : u1.rip = a.b.entry + 996 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := tokenMoveStep1 e f1 live1 p1
  let u2 := tokenMove1 u1
  have f2 : Framed a u2 := f1.sameMem rfl
  have live2 : u2.ms = none := live1
  have p2 : u2.rip = a.b.entry + 999 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have dst : u2.regs.rdi = tokenBase os.profile a.b := by
    change s.regs.rsp + 168 = _
    rw [h.sp];cases os <;> rfl
  have path : Path engine os.profile a.b ((tokenAlignLog a.b).take 2) s u2 := by
    simpa [observe,p0,p1,tokenAlignLog] using r0.append r1
  have scope : Scoped os.profile a.b ((tokenAlignLog a.b).take 2) := by
    exact fun ev he => tokenAlignScope e ev (List.mem_of_mem_take he)
  exact ⟨u2,.block path scope,⟨f2,live2,p2,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,h.mem⟩,dst,h.cursor,finish⟩

theorem tokenPointers (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 988 cur wire q 2)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c (((tokenAlignLog a.b).take 4).map Observation.step) s t ∧
      MarkedAt a t 1007 cur wire q 2 ∧
      t.regs.rdi = tokenBase os.profile a.b ∧ t.regs.rsi = cur ∧ t.regs.rdx = 16 ∧
      t.regs.rcx = tokenBase os.profile a.b ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  obtain ⟨u2,beginning,b,dst,src,kept⟩ := tokenAddresses e c h finish
  have f2 := b.frame
  have live2 := b.live
  have p2 : u2.rip = a.b.entry + 999 := b.pc
  have r2 := tokenMoveStep2 e f2 live2 p2
  let u3 := tokenMove2 u2
  have f3 : Framed a u3 := f2.sameMem rfl
  have live3 : u3.ms = none := live2
  have p3 : u3.rip = a.b.entry + 1004 := by
    change u2.rip + 5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := tokenMoveStep3 e f3 live3 p3
  let u4 := tokenMove3 u3
  have f4 : Framed a u4 := f3.sameMem rfl
  have live4 : u4.ms = none := live3
  have p4 : u4.rip = a.b.entry + 1007 := by
    change u3.rip + 3 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (((tokenAlignLog a.b).take 4).drop 2) u2 u4 := by
    simpa [observe,p2,p3,tokenAlignLog] using r2.append r3
  have scope : Scoped os.profile a.b (((tokenAlignLog a.b).take 4).drop 2) := by
    exact fun ev he => tokenAlignScope e ev (List.mem_of_mem_take (List.mem_of_mem_drop he))
  exact ⟨u4,beginning.append (.block path scope),⟨f4,live4,p4,b.sp,b.conn,b.cursor,b.stop,
    b.stage,b.df,b.ambient,b.mem⟩,dst,src,rfl,dst,kept⟩

theorem tokenAlign (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 988 cur wire q 2)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c ((tokenAlignLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if tokenMask os.profile a.b cur ≠ 0 then 1051 else 1015) cur wire q 2 ∧
      t.regs.rdi = tokenBase os.profile a.b ∧ t.regs.rsi = cur ∧ t.regs.rdx = 16 ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  obtain ⟨u4,start,keep,dst4,src4,num4,tmp,last4⟩ := tokenPointers e c h finish
  have p4 : u4.rip = a.b.entry + 1007 := keep.pc
  have f4 := keep.frame
  have live4 := keep.live
  have r4 := tokenMoveStep4 e f4 live4 p4
  let u5 := tokenMove4 u4
  have f5 : Framed a u5 := f4.sameMem rfl
  have live5 : u5.ms = none := live4
  have p5 : u5.rip = a.b.entry + 1010 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := tokenMoveStep5 e f5 live5 p5
  let u6 := tokenMove5 u5
  have f6 : Framed a u6 := f5.sameMem rfl
  have live6 : u6.ms = none := live5
  have p6 : u6.rip = a.b.entry + 1013 := by
    change u5.rip + 3 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := tokenMoveStep6 e f6 live6 p6
  have dst : u6.regs.rdi = tokenBase os.profile a.b := dst4
  have src : u6.regs.rsi = cur := src4
  have same : u6.regs.rcx = tokenBase os.profile a.b ||| cur := by
    rw [← tmp,← src4];rfl
  have flag : Cc.ne.eval u6.flags = decide (tokenMask os.profile a.b cur ≠ 0) := by
    change Cc.ne.eval (Flags.logic .b (Value.trunc .b u6.regs.rcx &&& 7) u5.undefBit.1 u5.flags) = _
    rw [tokenFlag,same];rfl
  have path : Path engine os.profile a.b ((tokenAlignLog a.b).drop 4) u4 (tokenMove6 u6) := by
    have steps := (r4.append r5).append r6
    simpa [observe,p4,p5,p6,tokenAlignLog] using steps
  have tail := Route.block (c := c) path (fun ev he => tokenAlignScope e ev (List.mem_of_mem_drop he))
  have run := start.append tail
  rw [← List.map_append,List.take_append_drop] at run
  unfold tokenMove6 at run
  rw [flag] at run
  by_cases split : tokenMask os.profile a.b cur ≠ 0
  · simp only [decide_eq_true_eq,if_pos split] at run ⊢
    have target : u6.rip + 2 + 36 = a.b.entry + 1051 := by
      rw [p6];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1051) = true :=
      (e.executable _ (e.geometry.site (d := 1051) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨f6.sameMem rfl,live6,rfl,keep.sp,keep.conn,keep.cursor,keep.stop,
      keep.stage,keep.df,keep.ambient,keep.mem⟩,dst,src,num4,last4⟩
  · simp only [decide_eq_true_eq,if_neg split] at run ⊢
    have target : u6.rip + 2 = a.b.entry + 1015 := by rw [p6,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f6.sameMem rfl,live6,rfl,keep.sp,keep.conn,keep.cursor,keep.stop,
      keep.stage,keep.df,keep.ambient,keep.mem⟩,dst,src,num4,last4⟩

end Quic.TPRead.X86_64
