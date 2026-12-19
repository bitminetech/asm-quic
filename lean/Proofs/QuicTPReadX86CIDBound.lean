import Proofs.QuicTPReadX86CIDBoundSites
import Proofs.QuicTPReadIdentity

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

def originalSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+892,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+897,4,[]⟩,
   ⟨b.entry+901,6,[]⟩]

theorem originalSizeScope (e : Loaded l a) : Scoped os.profile a.b (originalSizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 892)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8))
      (show reads os.profile a.b (cell os.profile a.b 16) 8 from
        .inr (.inr (g.frameRead (d := 16) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 897)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 901)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem originalSizeCheck (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 892 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (len : wordAt (bytes s.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val) :
    ∃ t, Route engine os.profile a.b c ((originalSizeLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if 20 < n.val then 1441 else 907) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧ t.regs.r8 = (BitVec.ofNat 64 n.val) ∧
      wordAt (bytes t.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val := by
  have pc := h.pc
  have load := cidOpStep0 e h.frame h.live pc
  let v := cidOp0 s
  have p0 : v.rip = a.b.entry + 897 := by
    change s.rip + 5 = _
    rw [pc,BitVec.add_assoc];rfl
  have val : v.regs.r8 = BitVec.ofNat 64 n.val := by
    change s.mem.readSize .q (s.regs.rsp+16) = _
    rw [h.sp]
    change s.mem.readSize .q (cell os.profile a.b 16) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide)),len]
  have r0 := cidOpStep1 (s := v) e (h.frame.sameMem rfl) h.live p0
  let u1 := cidOp1 v
  have p1 : u1.rip = a.b.entry + 901 := by
    change v.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := cidOpStep2 (s := u1) e (h.frame.sameMem rfl) h.live p1
  have path : Path engine os.profile a.b (originalSizeLog os.profile a.b) s (cidOp2 u1) := by
    have steps := load.append (r0.append r1)
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc,h.sp,cell,originalSizeLog,p0,p1] using steps
  have flag : Cc.a.eval u1.flags = decide (20 < n.val) := by
    change Cc.a.eval (Flags.sub .q v.regs.r8 20 v.flags) = _
    rw [unsignedHi,val,number_nat]
    rfl
  have run := Route.block (c := c) path (originalSizeScope e)
  unfold cidOp2 at run
  rw [flag] at run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.rip + 6 + 534 = a.b.entry + 1441 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val,len⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.rip + 6 = a.b.entry + 907 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val,len⟩


def initialSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1097,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+1102,4,[]⟩,
   ⟨b.entry+1106,6,[]⟩]

theorem initialSizeScope (e : Loaded l a) : Scoped os.profile a.b (initialSizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1097)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8))
      (show reads os.profile a.b (cell os.profile a.b 16) 8 from
        .inr (.inr (g.frameRead (d := 16) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1102)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1106)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem initialSizeCheck (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1097 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (len : wordAt (bytes s.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val) :
    ∃ t, Route engine os.profile a.b c ((initialSizeLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if 20 < n.val then 1441 else 1112) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧ t.regs.r8 = (BitVec.ofNat 64 n.val) ∧
      wordAt (bytes t.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val := by
  have pc := h.pc
  have load := cidOpStep3 e h.frame h.live pc
  let v := cidOp3 s
  have p0 : v.rip = a.b.entry + 1102 := by
    change s.rip + 5 = _
    rw [pc,BitVec.add_assoc];rfl
  have val : v.regs.r8 = BitVec.ofNat 64 n.val := by
    change s.mem.readSize .q (s.regs.rsp+16) = _
    rw [h.sp]
    change s.mem.readSize .q (cell os.profile a.b 16) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide)),len]
  have r0 := cidOpStep4 (s := v) e (h.frame.sameMem rfl) h.live p0
  let u1 := cidOp4 v
  have p1 : u1.rip = a.b.entry + 1106 := by
    change v.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := cidOpStep5 (s := u1) e (h.frame.sameMem rfl) h.live p1
  have path : Path engine os.profile a.b (initialSizeLog os.profile a.b) s (cidOp5 u1) := by
    have steps := load.append (r0.append r1)
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc,h.sp,cell,initialSizeLog,p0,p1] using steps
  have flag : Cc.a.eval u1.flags = decide (20 < n.val) := by
    change Cc.a.eval (Flags.sub .q v.regs.r8 20 v.flags) = _
    rw [unsignedHi,val,number_nat]
    rfl
  have run := Route.block (c := c) path (initialSizeScope e)
  unfold cidOp5 at run
  rw [flag] at run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.rip + 6 + 329 = a.b.entry + 1441 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val,len⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.rip + 6 = a.b.entry + 1112 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val,len⟩


def retrySizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1192,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+1197,4,[]⟩,
   ⟨b.entry+1201,6,[]⟩]

theorem retrySizeScope (e : Loaded l a) : Scoped os.profile a.b (retrySizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1192)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8))
      (show reads os.profile a.b (cell os.profile a.b 16) 8 from
        .inr (.inr (g.frameRead (d := 16) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1197)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1201)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retrySizeCheck (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1192 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (len : wordAt (bytes s.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val) :
    ∃ t, Route engine os.profile a.b c ((retrySizeLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if 20 < n.val then 1441 else 1207) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧ t.regs.r8 = (BitVec.ofNat 64 n.val) ∧
      wordAt (bytes t.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val := by
  have pc := h.pc
  have load := cidOpStep6 e h.frame h.live pc
  let v := cidOp6 s
  have p0 : v.rip = a.b.entry + 1197 := by
    change s.rip + 5 = _
    rw [pc,BitVec.add_assoc];rfl
  have val : v.regs.r8 = BitVec.ofNat 64 n.val := by
    change s.mem.readSize .q (s.regs.rsp+16) = _
    rw [h.sp]
    change s.mem.readSize .q (cell os.profile a.b 16) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide)),len]
  have r0 := cidOpStep7 (s := v) e (h.frame.sameMem rfl) h.live p0
  let u1 := cidOp7 v
  have p1 : u1.rip = a.b.entry + 1201 := by
    change v.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := cidOpStep8 (s := u1) e (h.frame.sameMem rfl) h.live p1
  have path : Path engine os.profile a.b (retrySizeLog os.profile a.b) s (cidOp8 u1) := by
    have steps := load.append (r0.append r1)
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc,h.sp,cell,retrySizeLog,p0,p1] using steps
  have flag : Cc.a.eval u1.flags = decide (20 < n.val) := by
    change Cc.a.eval (Flags.sub .q v.regs.r8 20 v.flags) = _
    rw [unsignedHi,val,number_nat]
    rfl
  have run := Route.block (c := c) path (retrySizeScope e)
  unfold cidOp8 at run
  rw [flag] at run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.rip + 6 + 234 = a.b.entry + 1441 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val,len⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.rip + 6 = a.b.entry + 1207 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val,len⟩

end Quic.TPRead.X86_64
