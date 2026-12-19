import Proofs.QuicTPReadX86LengthSites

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

def lengthLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+367,3,[]⟩,
   ⟨b.entry+370,6,[]⟩,
   ⟨b.entry+376,5,[(.write,cell p b 16,8)]⟩,
   ⟨b.entry+381,3,[]⟩,
   ⟨b.entry+384,3,[]⟩,
   ⟨b.entry+387,3,[]⟩,
   ⟨b.entry+390,6,[]⟩]

theorem lengthScope (e : Loaded l a) : Scoped os.profile a.b (lengthLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 367)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 370)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 16,8))
      (show writes os.profile a.b (cell os.profile a.b 16) 8 from
        .inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 381)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 387)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 390)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {q : Pending} {first len id : Address}

theorem lengthCheck (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 367 cur wire q) (nz : first ≠ 0)
    (src : s.regs.rax = first) (sizeWord : s.regs.rdx = len)
    (tag : wordAt (bytes s.mem) (cell os.profile a.b 8) = id) :
    ∃ t, Route engine os.profile a.b c ((lengthLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if (a.b.stop-first).toNat < len.toNat then 1441 else 396) cur wire q ∧
      t.regs.rax = first ∧ t.regs.rdx = len ∧
      wordAt (bytes t.mem) (cell os.profile a.b 8) = id ∧
      wordAt (bytes t.mem) (cell os.profile a.b 16) = len := by
  have p0 := h.pc
  have r0 := lengthOpStep0 (s := s) e (h.frame.sameMem rfl) h.live p0
  let u1 := lengthOp0 s
  have p1 : u1.rip = a.b.entry + 370 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have skip : Cc.e.eval u1.flags = false :=
    nonzeroTest (x := s.regs.rax) (by rw [src];exact nz) s.undefBit.1 s.flags
  have r1 := lengthOpStep1 (s := u1) e (h.frame.sameMem rfl) h.live p1 skip
  let u2 := lengthOp1 u1
  have p2 : u2.rip = a.b.entry + 376 := by
    change u1.rip + 6 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := lengthOpStep2 (s := u2) e (h.frame.sameMem rfl) h.live p2
  let u3 := lengthOp2 u2
  have p3 : u3.rip = a.b.entry + 381 := by
    change u2.rip + 5 = _
    rw [p2,BitVec.add_assoc];rfl
  have sp : u2.regs.rsp = a.b.fp os.profile := h.sp
  have dst : u2.regs.rsp + 16 = cell os.profile a.b 16 := by rw [sp];rfl
  have ok : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (e.geometry.frameWord (by cases os <;> decide) (by decide))
  obtain ⟨frame,store⟩ := store_at e (s := u2) (t := u3) (h.frame.sameMem rfl) (w := len) ok
    (by rw [← dst,← sizeWord];rfl)
  change bytes u3.mem = Quic.StreamFree.Registered.written (bytes s.mem) (cell os.profile a.b 16) len at store
  obtain ⟨mem,read⟩ := h.mem.spill e.geometry (by cases os <;> decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have kept : wordAt (bytes u3.mem) (cell os.profile a.b 8) = id := by
    have pos (i : Nat) (hi : i + 8 ≤ Quic.TPRead.Registered.frame os.profile) :
        (cell os.profile a.b i).toNat = (a.b.fp os.profile).toNat + i :=
      Quic.HeapAlloc.Registered.offset_nat e.geometry.frameValid hi (by decide)
    rw [store,Quic.StreamFree.Registered.wordPreserved _ _ _ _
      (by rw [pos 8 (by cases os <;> decide),pos 16 (by cases os <;> decide)];omega),tag]
  have r3 := lengthOpStep3 (s := u3) e (frame.sameMem rfl) h.live p3
  let u4 := lengthOp3 u3
  have p4 : u4.rip = a.b.entry + 384 := by
    change u3.rip + 3 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := lengthOpStep4 (s := u4) e (frame.sameMem rfl) h.live p4
  let u5 := lengthOp4 u4
  have p5 : u5.rip = a.b.entry + 387 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := lengthOpStep5 (s := u5) e (frame.sameMem rfl) h.live p5
  let u6 := lengthOp5 u5
  have p6 : u6.rip = a.b.entry + 390 := by
    change u5.rip + 3 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := lengthOpStep6 (s := u6) e (frame.sameMem rfl) h.live p6
  have path : Path engine os.profile a.b (lengthLog os.profile a.b) s (lengthOp6 u6) := by
    have steps := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6))))))
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,p1,p2,p3,p4,p5,p6,sp,cell,lengthLog] using steps
  have cond : Cc.a.eval u6.flags = decide ((a.b.stop-first).toNat < len.toNat) := by
    change Cc.a.eval (Flags.sub .q s.regs.rdx (s.regs.r13 - s.regs.rax) u5.flags) = _
    rw [unsignedHi,h.stop,src,sizeWord]
  have run := Route.block (c := c) path (lengthScope e)
  unfold lengthOp6 at run
  rw [cond] at run
  by_cases bad : (a.b.stop-first).toNat < len.toNat
  · simp only [decide_eq_true_eq,if_pos bad] at run ⊢
    have target : u6.rip + 6 + 1045 = a.b.entry + 1441 := by
      rw [p6];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry + 1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,mem⟩,
      src,sizeWord,kept,read⟩
  · simp only [decide_eq_true_eq,if_neg bad] at run ⊢
    have target : u6.rip + 6 = a.b.entry + 396 := by
      rw [p6];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,mem⟩,
      src,sizeWord,kept,read⟩

end Quic.TPRead.X86_64
