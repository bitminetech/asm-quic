import Proofs.QuicTPReadX86Scale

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

def udpBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+661,7,[]⟩,
   ⟨b.entry+668,6,[]⟩]

theorem udpBoundScope (e : Loaded l a) : Scoped os.profile a.b (udpBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 661)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 668)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkUdpBound (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 661 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (val : s.regs.rdx = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((udpBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if n.val < 1200 then 1441 else 674) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧ t.regs.rdx = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep0 e h.frame h.live p0
  let u1 := boundOp0 s
  have p1 : u1.rip = a.b.entry + 668 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep1 (s := u1) e (h.frame.sameMem rfl) h.live p1
  have path : Path engine os.profile a.b (udpBoundLog a.b) s (boundOp1 u1) := by
    have steps := r0.append r1
    simpa [observe,udpBoundLog,p0,p1] using steps
  have flag : Cc.b.eval u1.flags = decide (n.val < 1200) := by
    change Cc.b.eval (Flags.sub .q s.regs.rdx 1200 s.flags) = _
    rw [below,val,number_nat]
    rfl
  have run := Route.block (c := c) path (udpBoundScope e)
  unfold boundOp1 at run
  rw [flag] at run
  by_cases reject : n.val < 1200
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.rip + 6 + 767 = a.b.entry + 1441 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.rip + 6 = a.b.entry + 674 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩

def streamsBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+734,10,[]⟩,
   ⟨b.entry+744,3,[]⟩,
   ⟨b.entry+747,6,[]⟩]

theorem streamsBoundScope (e : Loaded l a) : Scoped os.profile a.b (streamsBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 734)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 744)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 747)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkStreamsBound (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 734 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (val : s.regs.rdx = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((streamsBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 2^60 < n.val then 1441 else 753) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧ t.regs.rdx = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep2 e h.frame h.live p0
  let u1 := boundOp2 s
  have p1 : u1.rip = a.b.entry + 744 := by
    change s.rip + 10 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep3 (s := u1) e (h.frame.sameMem rfl) h.live p1
  let u2 := boundOp3 u1
  have p2 : u2.rip = a.b.entry + 747 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := boundOpStep4 (s := u2) e (h.frame.sameMem rfl) h.live p2
  have path : Path engine os.profile a.b (streamsBoundLog a.b) s (boundOp4 u2) := by
    have steps := r0.append (r1.append r2)
    simpa [observe,streamsBoundLog,p0,p1,p2] using steps
  have flag : Cc.a.eval u2.flags = decide (2^60 < n.val) := by
    change Cc.a.eval (Flags.sub .q s.regs.rdx 1152921504606846976 s.flags) = _
    rw [unsignedHi,val,number_nat]
    rfl
  have run := Route.block (c := c) path (streamsBoundScope e)
  unfold boundOp4 at run
  rw [flag] at run
  by_cases reject : 2^60 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u2.rip + 6 + 688 = a.b.entry + 1441 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u2.rip + 6 = a.b.entry + 753 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩

def uniStreamsBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+768,10,[]⟩,
   ⟨b.entry+778,3,[]⟩,
   ⟨b.entry+781,6,[]⟩]

theorem uniStreamsBoundScope (e : Loaded l a) : Scoped os.profile a.b (uniStreamsBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 768)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 778)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 781)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkUniStreamsBound (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 768 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (val : s.regs.rdx = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((uniStreamsBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 2^60 < n.val then 1441 else 787) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧ t.regs.rdx = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep5 e h.frame h.live p0
  let u1 := boundOp5 s
  have p1 : u1.rip = a.b.entry + 778 := by
    change s.rip + 10 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep6 (s := u1) e (h.frame.sameMem rfl) h.live p1
  let u2 := boundOp6 u1
  have p2 : u2.rip = a.b.entry + 781 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := boundOpStep7 (s := u2) e (h.frame.sameMem rfl) h.live p2
  have path : Path engine os.profile a.b (uniStreamsBoundLog a.b) s (boundOp7 u2) := by
    have steps := r0.append (r1.append r2)
    simpa [observe,uniStreamsBoundLog,p0,p1,p2] using steps
  have flag : Cc.a.eval u2.flags = decide (2^60 < n.val) := by
    change Cc.a.eval (Flags.sub .q s.regs.rdx 1152921504606846976 s.flags) = _
    rw [unsignedHi,val,number_nat]
    rfl
  have run := Route.block (c := c) path (uniStreamsBoundScope e)
  unfold boundOp7 at run
  rw [flag] at run
  by_cases reject : 2^60 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u2.rip + 6 + 654 = a.b.entry + 1441 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u2.rip + 6 = a.b.entry + 787 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩

def exponentBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+798,4,[]⟩,
   ⟨b.entry+802,6,[]⟩]

theorem exponentBoundScope (e : Loaded l a) : Scoped os.profile a.b (exponentBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 798)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 802)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkExponentBound (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 798 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (val : s.regs.rdx = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((exponentBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 20 < n.val then 1441 else 808) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧ t.regs.rdx = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep8 e h.frame h.live p0
  let u1 := boundOp8 s
  have p1 : u1.rip = a.b.entry + 802 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep9 (s := u1) e (h.frame.sameMem rfl) h.live p1
  have path : Path engine os.profile a.b (exponentBoundLog a.b) s (boundOp9 u1) := by
    have steps := r0.append r1
    simpa [observe,exponentBoundLog,p0,p1] using steps
  have flag : Cc.a.eval u1.flags = decide (20 < n.val) := by
    change Cc.a.eval (Flags.sub .q s.regs.rdx 20 s.flags) = _
    rw [unsignedHi,val,number_nat]
    rfl
  have run := Route.block (c := c) path (exponentBoundScope e)
  unfold boundOp9 at run
  rw [flag] at run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.rip + 6 + 633 = a.b.entry + 1441 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.rip + 6 = a.b.entry + 808 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩

def delayBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+823,7,[]⟩,
   ⟨b.entry+830,6,[]⟩]

theorem delayBoundScope (e : Loaded l a) : Scoped os.profile a.b (delayBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 823)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 830)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkDelayBound (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 823 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (val : s.regs.rdx = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((delayBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 16384 ≤ n.val then 1441 else 836) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧ t.regs.rdx = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep10 e h.frame h.live p0
  let u1 := boundOp10 s
  have p1 : u1.rip = a.b.entry + 830 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep11 (s := u1) e (h.frame.sameMem rfl) h.live p1
  have path : Path engine os.profile a.b (delayBoundLog a.b) s (boundOp11 u1) := by
    have steps := r0.append r1
    simpa [observe,delayBoundLog,p0,p1] using steps
  have flag : Cc.ae.eval u1.flags = decide (16384 ≤ n.val) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rdx 16384 s.flags) = _
    rw [unsignedCarry,val,number_nat]
    rfl
  have run := Route.block (c := c) path (delayBoundScope e)
  unfold boundOp11 at run
  rw [flag] at run
  by_cases reject : 16384 ≤ n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.rip + 6 + 605 = a.b.entry + 1441 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.rip + 6 = a.b.entry + 836 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩

def cidLimitBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+862,4,[]⟩,
   ⟨b.entry+866,6,[]⟩]

theorem cidLimitBoundScope (e : Loaded l a) : Scoped os.profile a.b (cidLimitBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 862)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 866)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkCidLimitBound (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 862 cur wire q) (next : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (val : s.regs.rdx = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((cidLimitBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if n.val < 2 then 1441 else 872) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last ∧ t.regs.rdx = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep12 e h.frame h.live p0
  let u1 := boundOp12 s
  have p1 : u1.rip = a.b.entry + 866 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep13 (s := u1) e (h.frame.sameMem rfl) h.live p1
  have path : Path engine os.profile a.b (cidLimitBoundLog a.b) s (boundOp13 u1) := by
    have steps := r0.append r1
    simpa [observe,cidLimitBoundLog,p0,p1] using steps
  have flag : Cc.b.eval u1.flags = decide (n.val < 2) := by
    change Cc.b.eval (Flags.sub .q s.regs.rdx 2 s.flags) = _
    rw [below,val,number_nat]
    rfl
  have run := Route.block (c := c) path (cidLimitBoundScope e)
  unfold boundOp13 at run
  rw [flag] at run
  by_cases reject : n.val < 2
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.rip + 6 + 569 = a.b.entry + 1441 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.rip + 6 = a.b.entry + 872 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,next,val⟩

end Quic.TPRead.X86_64
