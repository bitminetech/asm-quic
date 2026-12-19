import Proofs.QuicTPReadX86PayloadSites
import Proofs.QuicTPReadSpan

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
variable {q : Pending} {first : Address} {body : Wire} {id n : Varint}

def payloadLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+396,3,[]⟩,
   ⟨b.entry+399,4,[]⟩,
   ⟨b.entry+403,5,[(.write,cell p b 24,8)]⟩,
   ⟨b.entry+408,5,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+413,4,[]⟩,
   ⟨b.entry+417,6,[]⟩]

theorem payloadScope (e : Loaded l a) : Scoped os.profile a.b (payloadLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 399)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 403)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 24,8))
      (show writes os.profile a.b (cell os.profile a.b 24) 8 from
        .inr (g.frameWord (off := 24) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8))
      (show reads os.profile a.b (cell os.profile a.b 8) 8 from
        .inr (.inr (g.frameRead (d := 8) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 413)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 417)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def resumeLoopLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1308,5,[(.read,cell p b 24,8)]⟩,
   ⟨b.entry+1313,5,[]⟩]

theorem resumeLoopScope (e : Loaded l a) : Scoped os.profile a.b (resumeLoopLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1308)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 24,8))
      (show reads os.profile a.b (cell os.profile a.b 24) 8 from
        .inr (.inr (g.frameRead (d := 24) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1313)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

/-- Live operands shared by the known-field dispatch and the unknown-ID skip. -/
structure Payload (a : Invocation os) (s : Cpu) (first : Address) (id n : Varint) : Prop where
  key : s.regs.rcx = BitVec.ofNat 64 id.val
  stored : wordAt (bytes s.mem) (cell os.profile a.b 8) = BitVec.ofNat 64 id.val
  len : wordAt (bytes s.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val
  finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = first + BitVec.ofNat 64 n.val

theorem setupPayload (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 396 cur wire q)
    (remaining : Remaining a.b (bytes a.initial.mem) first body)
    (src : s.regs.rax = first)
    (len : s.regs.rdx = BitVec.ofNat 64 n.val)
    (stored : wordAt (bytes s.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val)
    (tag : wordAt (bytes s.mem) (cell os.profile a.b 8) = BitVec.ofNat 64 id.val) :
    ∃ t, Route engine os.profile a.b c ((payloadLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if 16 < id.val then 1308 else 423) first body q ∧
      Payload a t first id n := by
  have p0 := h.pc
  have r0 := payloadOpStep0 (s := s) e (h.frame.sameMem rfl) h.live p0
  let u1 := payloadOp0 s
  have p1 : u1.rip = a.b.entry + 399 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := payloadOpStep1 (s := u1) e (h.frame.sameMem rfl) h.live p1
  let u2 := payloadOp1 u1
  have p2 : u2.rip = a.b.entry + 403 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := payloadOpStep2 (s := u2) e (h.frame.sameMem rfl) h.live p2
  let u3 := payloadOp2 u2
  have p3 : u3.rip = a.b.entry + 408 := by
    change u2.rip + 5 = _
    rw [p2,BitVec.add_assoc];rfl
  have sp2 : u2.regs.rsp = a.b.fp os.profile := h.sp
  have sp3 : u3.regs.rsp = a.b.fp os.profile := h.sp
  have dst : u2.regs.rsp + 24 = cell os.profile a.b 24 := by rw [sp2];rfl
  have ok : writes os.profile a.b (cell os.profile a.b 24) 8 :=
    .inr (e.geometry.frameWord (by cases os <;> decide) (by decide))
  have last : u2.regs.rcx = first + BitVec.ofNat 64 n.val := by
    change s.regs.rax + s.regs.rdx = _
    rw [src,len]
  obtain ⟨f,store⟩ := store_at e (s := u2) (t := u3) (h.frame.sameMem rfl)
    (w := first + BitVec.ofNat 64 n.val) ok (by rw [← dst,← last];rfl)
  change bytes u3.mem = Quic.StreamFree.Registered.written (bytes s.mem) (cell os.profile a.b 24)
    (first + BitVec.ofNat 64 n.val) at store
  obtain ⟨mem,read⟩ := h.mem.spill e.geometry (by cases os <;> decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have kept (d : Nat) (small : d ≤ 16) :
      wordAt (bytes u3.mem) (cell os.profile a.b d) = wordAt (bytes s.mem) (cell os.profile a.b d) := by
    have pos (i : Nat) (hi : i + 8 ≤ frame os.profile) :
        (cell os.profile a.b i).toNat = (a.b.fp os.profile).toNat + i :=
      Quic.HeapAlloc.Registered.offset_nat e.geometry.frameValid hi (by decide)
    have fit : d + 8 ≤ frame os.profile := by
      have : 24 ≤ frame os.profile := by cases os <;> decide
      omega
    rw [store,Quic.StreamFree.Registered.wordPreserved _ _ _ _
      (by rw [pos d fit,pos 24 (by cases os <;> decide)];omega)]
  have key : u3.mem.readSize .q (u3.regs.rsp+8) = BitVec.ofNat 64 id.val := by
    rw [sp3]
    change u3.mem.readSize .q (cell os.profile a.b 8) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 8) (by cases os <;> decide)),kept 8 (by decide),tag]
  have r3 := payloadOpStep3 (s := u3) e (f.sameMem rfl) h.live p3
  let u4 := payloadOp3 u3
  have p4 : u4.rip = a.b.entry + 413 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := payloadOpStep4 (s := u4) e (f.sameMem rfl) h.live p4
  let u5 := payloadOp4 u4
  have p5 : u5.rip = a.b.entry + 417 := by
    change u4.rip + 4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := payloadOpStep5 (s := u5) e (f.sameMem rfl) h.live p5
  have path : Path engine os.profile a.b (payloadLog os.profile a.b) s (payloadOp5 u5) := by
    have steps := r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,p1,p2,p3,p4,p5,sp2,sp3,cell,payloadLog] using steps
  have cond : Cc.a.eval u5.flags = decide (16 < id.val) := by
    change Cc.a.eval (Flags.sub .q (u3.mem.readSize .q (u3.regs.rsp+8)) 16 u4.flags) = _
    rw [unsignedHi,key,number_nat];rfl
  have run := Route.block (c := c) path (payloadScope e)
  unfold payloadOp5 at run
  rw [cond] at run
  by_cases unknown : 16 < id.val
  · simp only [decide_eq_true_eq,if_pos unknown] at run ⊢
    have target : u5.rip + 6 + 885 = a.b.entry + 1308 := by
      rw [p5];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry + 1308) = true :=
      (e.executable _ (e.geometry.site (d := 1308) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨f.sameMem rfl,h.live,rfl,h.sp,h.conn,src,h.stop,h.stage,h.df,h.ambient,mem.move remaining⟩,
      key,(kept 8 (by decide)).trans tag,(kept 16 (by decide)).trans stored,read⟩
  · simp only [decide_eq_true_eq,if_neg unknown] at run ⊢
    have target : u5.rip + 6 = a.b.entry + 423 := by
      rw [p5];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.sameMem rfl,h.live,rfl,h.sp,h.conn,src,h.stop,h.stage,h.df,h.ambient,mem.move remaining⟩,
      key,(kept 8 (by decide)).trans tag,(kept 16 (by decide)).trans stored,read⟩

end Quic.TPRead.X86_64
