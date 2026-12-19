import Proofs.QuicTPReadX86GateSites
import Proofs.QuicTPReadGate

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 450000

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

theorem MarkedAt.note (h : MarkedAt a s i cur wire q key)
    (known : key ≤ 16) (fresh : key ∉ q.seen) (other : key ≠ 2) :
    LoopAt a s i cur wire {q with seen := key :: q.seen} :=
  ⟨h.frame,h.live,h.pc,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,
    h.mem.note known fresh other⟩

def migrationLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1064,6,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+1070,6,[]⟩]

theorem migrationScope (e : Loaded l a) : Scoped os.profile a.b (migrationLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1064)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8))
      (show reads os.profile a.b (cell os.profile a.b 16) 8 from
        .inr (.inr (g.frameRead (d := 16) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1070)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def migrationPassLog (b : Buffers) : List Event :=
  [⟨b.entry+1076,5,[]⟩]

theorem migrationPassScope (e : Loaded l a) : Scoped os.profile a.b (migrationPassLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1076)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem migrationCheck (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1064 cur wire q)
    (len : wordAt (bytes s.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 n.val)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c ((migrationLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if n.val = 0 then 1076 else 1441) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have p0 := h.pc
  have r0 := gateOpStep0 e h.frame h.live h.pc
  let u := gateOp0 s
  have pc : u.rip = a.b.entry + 1070 := by
    change s.rip + 6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := gateOpStep1 (s := u) e (h.frame.sameMem rfl) h.live pc
  have path : Path engine os.profile a.b (migrationLog os.profile a.b) s (gateOp1 u) := by
    have steps := r0.append r1
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.sp,cell,migrationLog] using steps
  have run := Route.block (c := c) path (migrationScope e)
  have flag : Cc.ne.eval u.flags = decide (¬ (n.val = 0)) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+16)) 0 s.flags) = _
    rw [different,h.sp]
    change decide (s.mem.readSize .q (cell os.profile a.b 16) ≠ 0) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide)),len]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,lengthZero]
  unfold gateOp1 at run
  rw [flag] at run
  by_cases ok : n.val = 0
  · have good : ¬ ¬ (n.val = 0) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1076 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,finish⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at run ⊢
    have target : u.rip + 6 + 365 = a.b.entry + 1441 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,finish⟩

theorem migrationPass (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1076 cur wire q) (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c ((migrationPassLog a.b).map Observation.step) s t ∧
      LoopAt a t 1308 cur wire q ∧ wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have step := gateOpStep2 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (migrationPassLog a.b) s (gateOp2 s) := by
    simpa [observe,h.pc,migrationPassLog] using step
  have run := Route.block (c := c) path (migrationPassScope e)
  have target : s.rip + 5 + 227 = a.b.entry + 1308 := by
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1308) = true :=
    (e.executable _ (e.geometry.site (d := 1308) (by rw [size os];decide))).2
  rw [gateOp2,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,h.mem⟩,finish⟩

def preferredLog (b : Buffers) : List Event :=
  [⟨b.entry+1081,5,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+1086,6,[]⟩]

theorem preferredScope (e : Loaded l a) : Scoped os.profile a.b (preferredLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1081)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1086)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def preferredPassLog (b : Buffers) : List Event :=
  [⟨b.entry+1092,5,[]⟩]

theorem preferredPassScope (e : Loaded l a) : Scoped os.profile a.b (preferredPassLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1092)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem preferredCheck (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1081 cur wire q)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c ((preferredLog a.b).map Observation.step) s t ∧
      LoopAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 1092 else 1441) cur wire q ∧
      wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have p0 := h.pc
  have r0 := gateOpStep3 e h.frame h.live h.pc
  let u := gateOp3 s
  have pc : u.rip = a.b.entry + 1086 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := gateOpStep4 (s := u) e (h.frame.sameMem rfl) h.live pc
  have path : Path engine os.profile a.b (preferredLog a.b) s (gateOp4 u) := by
    have steps := r0.append r1
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.conn,preferredLog] using steps
  have run := Route.block (c := c) path (preferredScope e)
  have flag : Cc.ne.eval u.flags = decide (¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false)) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags) = _
    rw [different,h.conn]
    rw [read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,roleZero]
  unfold gateOp4 at run
  rw [flag] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1092 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,finish⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at run ⊢
    have target : u.rip + 6 + 349 = a.b.entry + 1441 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,finish⟩

theorem preferredPass (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1092 cur wire q) (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last) :
    ∃ t, Route engine os.profile a.b c ((preferredPassLog a.b).map Observation.step) s t ∧
      LoopAt a t 1308 cur wire q ∧ wordAt (bytes t.mem) (cell os.profile a.b 24) = last := by
  have step := gateOpStep5 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (preferredPassLog a.b) s (gateOp5 s) := by
    simpa [observe,h.pc,preferredPassLog] using step
  have run := Route.block (c := c) path (preferredPassScope e)
  have target : s.rip + 5 + 211 = a.b.entry + 1308 := by
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1308) = true :=
    (e.executable _ (e.geometry.site (d := 1308) (by rw [size os];decide))).2
  rw [gateOp5,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,h.mem⟩,finish⟩

end Quic.TPRead.X86_64
